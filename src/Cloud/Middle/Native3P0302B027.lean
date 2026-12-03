import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0302B027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(0,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(0,3537118876014220),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR00RLL : native3View.lookup (302,1253,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1253,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR00RRL : native3View.lookup (302,1253,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1253,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (302,1253,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,14148475504056880),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR01LRL : native3View.lookup (302,1253,2,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1253,2,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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

def boxR01R : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (302,1253,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR02LRL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,5305678314021330),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(5305678314021330,7074237752028440),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR02RLL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,5305678314021330),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(5305678314021330,7074237752028440),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR02RLR : native3View.lookup (302,1254,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1254,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR02RRL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,5305678314021330),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(5305678314021330,7074237752028440),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (302,1254,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR03LRL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,5305678314021330),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(5305678314021330,7074237752028440),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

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

def boxR03R : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR03RLL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,5305678314021330),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(5305678314021330,7074237752028440),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR03RLR : native3View.lookup (302,1255,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1255,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR03RRL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(3537118876014220,5305678314021330),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(5305678314021330,7074237752028440),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR03RRR : native3View.lookup (302,1255,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1255,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (302,1255,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR04LLL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR04LLL : native3View.lookup (302,1256,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1256,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR04LRL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR04LRL : native3View.lookup (302,1256,1,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1256,1,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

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

def boxR04R : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR04RLL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR04RLL : native3View.lookup (302,1256,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1256,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR04RRL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR04RRL : native3View.lookup (302,1256,3,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1256,3,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (302,1256,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (302,1256,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR06LLL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR06LLL : native3View.lookup (302,1257,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1257,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR06LRL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR06LRL : native3View.lookup (302,1257,1,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1257,1,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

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

def boxR06R : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR06RLL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR06RLL : native3View.lookup (302,1257,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1257,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR06RRL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR06RRL : native3View.lookup (302,1257,3,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1257,3,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (302,1257,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (302,1257,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR08LLL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR08RLL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR08RLL : native3View.lookup (302,1259,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1259,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (302,1259,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (302,1259,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR10LLL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR10LLL : native3View.lookup (302,1260,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1260,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR10RLL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR10RLL : native3View.lookup (302,1260,1,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1260,1,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR10RRL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR10RRL : native3View.lookup (302,1260,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1260,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (302,1260,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (302,1260,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(0,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(0,3537118876014220),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR12RLL : native3View.lookup (302,1261,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1261,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR12RRL : native3View.lookup (302,1261,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1261,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (302,1261,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,14148475504056880),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR13LLL : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR13LRL : native3View.lookup (302,1261,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1261,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(3537118876014219,4716158501352293),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (302,1261,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR14LLL : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR14LLL : native3View.lookup (302,1267,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1267,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(8842797190035550,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR14LLR : native3View.lookup (302,1267,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1267,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR14LRL : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR14LRL : native3View.lookup (302,1267,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1267,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(8842797190035550,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR14RLL : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR14RLL : native3View.lookup (302,1267,3,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1267,3,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(8842797190035550,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR14RLR : native3View.lookup (302,1267,4,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1267,4,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR14RRL : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR14RRL : native3View.lookup (302,1267,5,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1267,5,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(2358079250676146,3537118876014219),(122030601222490594,122914880941494149),(8842797190035550,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (302,1267,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(3537118876014219,4716158501352293),(122030601222490594,122914880941494149),(0,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(3537118876014219,4716158501352293),(122030601222490594,122914880941494149),(0,3537118876014220),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(3537118876014219,4716158501352293),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(3537118876014219,4716158501352293),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(3537118876014219,4716158501352293),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(3537118876014219,4716158501352293),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(3537118876014219,4716158501352293),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(3537118876014219,4716158501352293),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR15RRL : native3View.lookup (302,1270,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1270,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(3537118876014219,4716158501352293),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (302,1270,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0302B027
