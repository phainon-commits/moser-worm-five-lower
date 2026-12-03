import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0318B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,14148475504056880),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR00L : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,14148475504056880),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR00LL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR00LLL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (318,60,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,60,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR00LRL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LRL : native3View.lookup (318,60,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,60,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR00LRR : native3View.lookup (318,60,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,60,2,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,14148475504056880),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (318,60,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR01LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01LLL : native3View.lookup (318,61,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,61,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨14388299759120128,[4, 0, 2, 8, 3, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨51598996400821504,[6, 4, 7, 0, 2, 8, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4186206054142464,[8, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1884091823843840,[4, 0, 8, 10, 1, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR01LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01LRL : native3View.lookup (318,61,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,61,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨14388299759120128,[4, 0, 2, 8, 3, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨51598996400821504,[6, 4, 7, 0, 2, 8, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4186206054142464,[8, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1884091823843840,[4, 0, 8, 10, 1, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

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

def boxR01R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨14388299759120128,[4, 0, 2, 8, 3, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨51598996400821504,[6, 4, 7, 0, 2, 8, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4186206054142464,[8, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1884091823843840,[4, 0, 8, 10, 1, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)) .done))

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

theorem source_R01 : hybridView.lookup (318,61,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR02L : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR02LL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02LLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR02LLL : native3View.lookup (318,67,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,67,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR02LLR : native3View.lookup (318,67,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,67,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (0,1) .done .done)) .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]

def boxR02RL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194)]

def boxR02RLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (318,67,2,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,67,2,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]

def boxR02RRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]

theorem exactR02RRL : native3View.lookup (318,67,3,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,67,3,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,1) (.branch (2,0) .done .done) .done)) .done)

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

theorem source_R02 : hybridView.lookup (318,67,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR03L : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR03LL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR03LLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR03LRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR03LRL : native3View.lookup (318,67,4,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,67,4,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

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

def boxR03R : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (2,3) (.branch (0,1) .done .done) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (318,67,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR04L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR04LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR04LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR04LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04LRL : native3View.lookup (318,86,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,86,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (318,86,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(0,1359848396685639),(8610882487532388,10763603109415485),(0,5439393586742556),(0,8610882487532388)]

def boxR05L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(0,1359848396685639),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,0) (.branch (0,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done) .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(0,1359848396685639),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR05RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(0,1359848396685639),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨37574077830582272,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨17156135726149632,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨17327380481196032,[4, 0, 2, 8, 1, 6]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(0,1359848396685639),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done .done) .done)

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (318,126,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(0,1359848396685639),(8610882487532388,10763603109415485),(0,5439393586742556),(0,8610882487532388)]

def boxR06L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(0,1359848396685639),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(0,1359848396685639),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (318,126,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]

def boxR07L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR07LL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR07LLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (318,187,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,187,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨35339330718580736,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨554267261638144,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨29544543555644416,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5687056411109888,[6, 4, 7, 0, 2, 8, 3, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨932396090954752,[8, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 0 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨35339330718580736,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨554267261638144,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨29544543555644416,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5687056411109888,[6, 4, 7, 0, 2, 8, 3, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨932396090954752,[8, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,0) (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done) .done))

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨35339330718580736,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨554267261638144,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨29544543555644416,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5687056411109888,[6, 4, 7, 0, 2, 8, 3, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨932396090954752,[8, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (318,187,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]

def boxR08L : Box := [(0,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR08LL : Box := [(0,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR08LLL : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨29905935916255744,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨42151658121672192,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (318,190,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,190,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 0 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨29905935916255744,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨42151658121672192,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(4716158501352293,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,3) .done .done))

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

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

def boxR08R : Box := [(0,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR08RL : Box := [(0,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨29905935916255744,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨42151658121672192,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(4716158501352293,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (318,190,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]

def boxR09L : Box := [(0,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR09LL : Box := [(0,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done .done) .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (318,190,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR10LL : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨36036981508744192,[1, 6, 4, 0, 2, 5]⟩,.terminal⟩,⟨⟨36020612529183744,[1, 6, 4, 7, 0, 2, 5]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR10LRL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,3537118876014220),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR10LRL : native3View.lookup (318,210,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,210,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨36036981508744192,[1, 6, 4, 0, 2, 5]⟩,.terminal⟩,⟨⟨36020612529183744,[1, 6, 4, 7, 0, 2, 5]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,3537118876014220),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (318,210,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR11LL : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨36036981508744192,[1, 6, 4, 0, 2, 5]⟩,.terminal⟩,⟨⟨36020612529183744,[1, 6, 4, 7, 0, 2, 5]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR11LRL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR11LRL : native3View.lookup (318,210,1,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,210,1,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (318,210,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,2719696793371278),(9687242798473936,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,2719696793371278),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR12LL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,2719696793371278),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,2719696793371278),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (2,0) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,1) (.branch (1,3) (.branch (2,1) .done .done) .done) .done))) .done) .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,2719696793371278),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (318,220,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]

def boxR13RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR13RLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,3) (.branch (0,0) .done .done) .done) .done)

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (318,232,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨13759307335537664,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨58298286702390272,[4, 0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,1) .done (.branch (0,0) .done (.branch (1,0) (.branch (0,3) (.branch (1,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done) .done) .done))) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (318,256,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR15LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR15LLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-1359848396685640,0),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨19922037478953216,[4, 0, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨221367093809408,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨43960212098734592,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7953977366430720,[6, 4, 0, 2, 5, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-1359848396685640,0),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨19922037478953216,[4, 0, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨221367093809408,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨43960212098734592,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7953977366430720,[6, 4, 0, 2, 5, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨19922037478953216,[4, 0, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨221367093809408,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨43960212098734592,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7953977366430720,[6, 4, 0, 2, 5, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (318,266,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0318B000
