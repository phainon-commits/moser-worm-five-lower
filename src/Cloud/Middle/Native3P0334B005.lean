import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (334,314,4,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,314,4,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨28262051450729728,[4, 0, 8, 5, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2220863733775104,[1, 4, 7, 0, 8, 3]⟩,.terminal⟩,⟨⟨5287568813678848,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨36287110039744256,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00LRL : native3View.lookup (334,314,5,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,314,5,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨28262051450729728,[4, 0, 8, 5, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2220863733775104,[1, 4, 7, 0, 8, 3]⟩,.terminal⟩,⟨⟨5287568813678848,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨36287110039744256,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨28262051450729728,[4, 0, 8, 5, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2220863733775104,[1, 4, 7, 0, 8, 3]⟩,.terminal⟩,⟨⟨5287568813678848,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨36287110039744256,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,314,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR01LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (334,314,6,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,314,6,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨28262051450729728,[4, 0, 8, 5, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2220863733775104,[1, 4, 7, 0, 8, 3]⟩,.terminal⟩,⟨⟨5287568813678848,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨36287110039744256,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01LRL : native3View.lookup (334,314,7,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,314,7,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨28262051450729728,[4, 0, 8, 5, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2220863733775104,[1, 4, 7, 0, 8, 3]⟩,.terminal⟩,⟨⟨5287568813678848,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨36287110039744256,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨28262051450729728,[4, 0, 8, 5, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2220863733775104,[1, 4, 7, 0, 8, 3]⟩,.terminal⟩,⟨⟨5287568813678848,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨36287110039744256,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (334,314,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR02L : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR02RLL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨21748984725622016,[3, 1, 6, 4, 7, 0, 8]⟩,(.rotate 6 .terminal)⟩,⟨⟨39054298467399680,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11254310844906240,[3, 1, 6, 4, 7, 0, 2]⟩,(.rotate 6 .terminal)⟩] (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 10, 1, 4, 7, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def boxR02RRL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨21748984725622016,[3, 1, 6, 4, 7, 0, 8]⟩,(.rotate 6 .terminal)⟩,⟨⟨39054298467399680,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11254310844906240,[3, 1, 6, 4, 7, 0, 2]⟩,(.rotate 6 .terminal)⟩] (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 10, 1, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done .done) .done)) .done))

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (334,319,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,319,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR04L : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR04LL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR04LLL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨21748984725622016,[3, 1, 6, 4, 7, 0, 8]⟩,(.rotate 6 .terminal)⟩,⟨⟨39054298467399680,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11254310844906240,[3, 1, 6, 4, 7, 0, 2]⟩,(.rotate 6 .terminal)⟩] (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR04LLR : native3View.lookup (334,319,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,319,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def boxR04LRL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨21748984725622016,[3, 1, 6, 4, 7, 0, 8]⟩,(.rotate 6 .terminal)⟩,⟨⟨39054298467399680,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11254310844906240,[3, 1, 6, 4, 7, 0, 2]⟩,(.rotate 6 .terminal)⟩] (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (2,3) .done .done))

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,319,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR05L : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(0,3537118876014220),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RL : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RRL : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 6, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR05RRR : native3View.lookup (334,322,0,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,322,0,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,322,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR06L : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LL : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LRL : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR06LRL : native3View.lookup (334,322,1,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,322,1,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR06LRR : native3View.lookup (334,322,2,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,322,2,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,322,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07RLL : native3View.lookup (334,328,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,328,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,328,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR08RLL : native3View.lookup (334,328,1,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,328,1,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,328,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,328,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RLL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10RLL : native3View.lookup (334,328,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,328,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,328,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR11L : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR11LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR11LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (1,0) .done .done) .done)

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨25750229706939392,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨25634232865553152,[4, 0, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨12811366944237568,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5082024262102528,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨2779740259095296,[3, 1, 6, 4, 7, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨25750229706939392,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨25634232865553152,[4, 0, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨12811366944237568,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5082024262102528,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨2779740259095296,[3, 1, 6, 4, 7, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR11RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR11RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,0),(4305441243766194,5381801554707742),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,0),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨25750229706939392,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨25634232865553152,[4, 0, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨12811366944237568,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5082024262102528,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨2779740259095296,[3, 1, 6, 4, 7, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,3) .done .done))

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨25750229706939392,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨25634232865553152,[4, 0, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨12811366944237568,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5082024262102528,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨2779740259095296,[3, 1, 6, 4, 7, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,331,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 3, 1, 4, 12, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (334,340,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,340,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R12 : hybridView.lookup (334,340,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13RLL : native3View.lookup (334,340,1,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,340,1,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (334,340,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(0,7074237752028440),(0,679924198342819),(3767261088295419,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14L : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(0,7074237752028440),(0,679924198342819),(3767261088295419,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 5, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(0,7074237752028440),(0,679924198342819),(3767261088295419,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RL : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(0,3537118876014220),(0,679924198342819),(3767261088295419,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(0,679924198342819),(3767261088295419,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRL : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(0,679924198342819),(3767261088295419,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(0,679924198342819),(3767261088295419,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR14RRR : native3View.lookup (334,345,0,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,345,0,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,345,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(0,7074237752028440),(0,679924198342819),(3767261088295419,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR15L : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(0,7074237752028440),(0,679924198342819),(3767261088295419,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 5, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(0,7074237752028440),(0,679924198342819),(3767261088295419,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR15RL : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(0,3537118876014220),(0,679924198342819),(3767261088295419,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(0,679924198342819),(3767261088295419,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR15RRL : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(0,679924198342819),(3767261088295419,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR15RRL : native3View.lookup (334,345,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,345,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(0,679924198342819),(3767261088295419,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-1359848396685640,0),(0,2152720621883097)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,345,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B005
