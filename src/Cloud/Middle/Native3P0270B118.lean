import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B118
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(0,7074237752028440),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(0,3537118876014220),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,8888,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(7074237752028440,14148475504056880),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR01LLL : native3View.lookup (270,8888,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8888,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

theorem exactR01LLR : native3View.lookup (270,8888,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8888,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,8888,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,8889,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR03LLL : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,8889,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,8896,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨67082080915232768,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨4975513122695168,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨67082080915232768,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨4975513122695168,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (270,8896,0,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8896,0,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,8896,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 3 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,8896,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR07LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,8896,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR08LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,8896,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,8904,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR10LLL : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,8904,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨36094073670324992,[7, 12, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 7 true (.side 9 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25415095694789888,[7, 0, 9, 8, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10548424672813056,[4, 7, 12, 9, 2, 8, 1, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨36094073670324992,[7, 12, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 7 true (.side 9 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25415095694789888,[7, 0, 9, 8, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10548424672813056,[4, 7, 12, 9, 2, 8, 1, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,8907,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨36094073670324992,[7, 12, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 7 true (.side 9 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25415095694789888,[7, 0, 9, 8, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10548424672813056,[4, 7, 12, 9, 2, 8, 1, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,8907,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (270,8913,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR14RLL : native3View.lookup (270,8913,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8913,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14RLR : native3View.lookup (270,8913,1,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8913,1,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,8913,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR15L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR15LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 4, 7, 9]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7, 9]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,8913,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B118
