import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0364B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR00L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR00LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR00LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

theorem exactR00LLR : native3View.lookup (364,863,4,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,863,4,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR00LRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 4, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,3) .done .done) .done)

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

theorem exactR00LRR : native3View.lookup (364,863,5,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,863,5,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (364,863,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR01L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR01LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR01LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

theorem exactR01LLL : native3View.lookup (364,863,6,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,863,6,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR01LRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

theorem exactR01LRL : native3View.lookup (364,863,7,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,863,7,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 6, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (364,863,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (364,868,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR03RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨25277859607477760,[4, 0, 9, 2, 3, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46779734430450176,[1, 4, 0, 9, 2, 10]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (364,901,0,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,901,0,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (364,901,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR04RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨25277859607477760,[4, 0, 9, 2, 3, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46779734430450176,[1, 4, 0, 9, 2, 10]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

theorem exactR04RLR : native3View.lookup (364,901,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,901,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR04RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨25277859607477760,[4, 0, 9, 2, 3, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46779734430450176,[1, 4, 0, 9, 2, 10]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

theorem exactR04RRR : native3View.lookup (364,901,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,901,2,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (364,901,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (364,901,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR06RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨18973719061105152,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨53083874976822784,[2, 10, 1, 4, 0, 9]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

theorem exactR06RRR : native3View.lookup (364,903,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,903,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (364,903,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR07RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨18973719061105152,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨53083874976822784,[2, 10, 1, 4, 0, 9]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

theorem exactR07RLR : native3View.lookup (364,903,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,903,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR07RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨18973719061105152,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨53083874976822784,[2, 10, 1, 4, 0, 9]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

theorem exactR07RRR : native3View.lookup (364,903,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,903,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (364,903,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (1,3) .done .done) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (364,903,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR09LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

theorem exactR09LLR : native3View.lookup (364,905,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,905,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done .done))

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (364,905,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

theorem exactR10LLR : native3View.lookup (364,905,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,905,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

theorem exactR10LRR : native3View.lookup (364,905,2,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,905,2,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (364,905,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR11LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

theorem exactR11LLR : native3View.lookup (364,905,3,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,905,3,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (364,905,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR12LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR12LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

theorem exactR12LLR : native3View.lookup (364,905,4,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,905,4,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (364,905,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,10878787173485113),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

theorem exactR13LLR : native3View.lookup (364,907,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,907,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR13LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

theorem exactR13LRR : native3View.lookup (364,907,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,907,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (364,907,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,10878787173485113),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

theorem exactR14LLR : native3View.lookup (364,907,2,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,907,2,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def boxR14LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

theorem exactR14LRR : native3View.lookup (364,907,3,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,907,3,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (364,907,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,10878787173485113),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

theorem exactR15LLR : native3View.lookup (364,907,4,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,907,4,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR15LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

theorem exactR15LRR : native3View.lookup (364,907,5,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,907,5,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (364,907,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0364B005
