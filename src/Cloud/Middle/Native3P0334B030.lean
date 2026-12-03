import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LLL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (334,1100,2,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1100,2,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (334,1100,3,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1100,3,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,1100,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LLL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (334,1100,4,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1100,4,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (334,1100,5,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1100,5,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR01RLL : native3View.lookup (334,1100,6,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1100,6,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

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

theorem source_R01 : hybridView.lookup (334,1100,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(0,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR02L : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨17869389387891456,[4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16064384418634496,[1, 4, 7, 12, 0, 2, 5]⟩,.terminal⟩,⟨⟨4331575709526272,[4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10667132855547904,[7, 0, 9, 2, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23125111666327808,[7, 0, 9, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,1101,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03L : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03RL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR03RLL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR03RRL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,1102,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR04L : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR04RLL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR04RLR : native3View.lookup (334,1102,0,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1102,0,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]

def boxR04RRL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(0,1076360310941548)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR04RRR : native3View.lookup (334,1102,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1102,1,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,1102,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR05LLL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR05LLR : native3View.lookup (334,1102,2,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1102,2,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR05LRL : native3View.lookup (334,1102,3,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1102,3,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR05RLL : native3View.lookup (334,1102,4,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1102,4,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR05RLR : native3View.lookup (334,1102,5,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1102,5,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR05RRL : native3View.lookup (334,1102,6,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1102,6,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,1102,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06L : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR06LLL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7, 12, 0]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 4, 7, 12, 0]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR06LRL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR06LRR : native3View.lookup (334,1102,7,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1102,7,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,1102,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,1) .done (.branch (1,0) .done .done)))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,1102,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR08L : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR08LL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR08LLL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR08LLR : native3View.lookup (334,1102,8,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1102,8,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]

def boxR08LRL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(0,1076360310941548)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR08LRR : native3View.lookup (334,1102,9,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1102,9,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,1102,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09LLL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR09LLL : native3View.lookup (334,1102,10,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1102,10,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] (.branch (2,3) (.branch (2,0) .done .done) .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,1102,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,7074237752028440),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,7074237752028440),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,7074237752028440),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,1105,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,7074237752028440),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,7074237752028440),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,7074237752028440),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR11RLR : native3View.lookup (334,1105,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1105,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (334,1105,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1105,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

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

theorem source_R11 : hybridView.lookup (334,1105,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LLL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (334,1105,2,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1105,2,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR12LLR : native3View.lookup (334,1105,3,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1105,3,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,1105,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR13LL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR13LLL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (334,1105,4,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1105,4,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR13LLR : native3View.lookup (334,1105,5,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1105,5,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR13RLL : native3View.lookup (334,1105,6,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1105,6,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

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

theorem source_R13 : hybridView.lookup (334,1105,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR14L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨24699397533929472,[4, 7, 12, 0, 9, 8, 5, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20926680061684992,[2, 10, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17596297856892928,[7, 0, 9, 2, 3, 10, 1, 11, 4]⟩,(.cut 3 8 true (.side 3 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7314395686487296,[4, 7, 12, 0, 9, 2, 5, 3, 10, 1]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1520822898933248,[7, 0, 9, 8, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,1106,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (334,1109,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B030
