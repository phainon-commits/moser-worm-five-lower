import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LLL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (334,248,1,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,248,1,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨30241345769008896,[4, 0, 8, 2, 3, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18124162763515136,[0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨23692085505403904,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,248,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LLL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(0,3537118876014220),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 12, 9]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (2,0) .done .done)))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (334,250,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR02LL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR02LLL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(0,3537118876014220),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02LLR : native3View.lookup (334,250,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,250,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR02LRL : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(0,3537118876014220),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02LRR : native3View.lookup (334,250,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,250,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,250,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LLL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (334,250,2,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,250,2,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (334,250,3,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,250,3,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LRL : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LRR : native3View.lookup (334,250,4,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,250,4,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,250,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR04LL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR04LLL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (334,250,5,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,250,5,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR04LRL : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (334,250,6,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,250,6,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,250,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨43550751342662912,[4, 0, 8, 2, 3, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16544237018355712,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨11962605676909312,[8, 2, 1, 4, 0]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 12, 9]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,251,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨43550751342662912,[4, 0, 8, 2, 3, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16544237018355712,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨11962605676909312,[8, 2, 1, 4, 0]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LRL : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(0,3537118876014220),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06LRR : native3View.lookup (334,251,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,251,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,251,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07LL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨43550751342662912,[4, 0, 8, 2, 3, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16544237018355712,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨11962605676909312,[8, 2, 1, 4, 0]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07LRL : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR07LRR : native3View.lookup (334,251,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,251,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,251,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR08LL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨43550751342662912,[4, 0, 8, 2, 3, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16544237018355712,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨11962605676909312,[8, 2, 1, 4, 0]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR08LRL : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR08LRL : native3View.lookup (334,251,2,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,251,2,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,251,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def boxR09L : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LL : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LRL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR09LRL : native3View.lookup (334,254,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,254,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,254,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def boxR10L : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LLL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR10LLL : native3View.lookup (334,254,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,254,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR10LLR : native3View.lookup (334,254,2,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,254,2,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LRL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR10LRL : native3View.lookup (334,254,3,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,254,3,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR10LRR : native3View.lookup (334,254,4,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,254,4,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,254,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,6799241983428195),(0,4305441243766194),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(5439393586742556,6799241983428195),(0,4305441243766194),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨42053846334822400,[4, 0, 8, 2, 3, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨256397938874112,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨14337851125292032,[8, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨15409498638939392,[0, 2, 5, 1, 4]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(5439393586742556,6799241983428195),(0,4305441243766194),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR11RL : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(5439393586742556,6799241983428195),(0,4305441243766194),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR11RLL : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(5439393586742556,6799241983428195),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨42053846334822400,[4, 0, 8, 2, 3, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨256397938874112,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨14337851125292032,[8, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨15409498638939392,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(5439393586742556,6799241983428195),(0,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR11RLR : native3View.lookup (334,259,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,259,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(0,4305441243766194),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR11RRL : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨42053846334822400,[4, 0, 8, 2, 3, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨256397938874112,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨14337851125292032,[8, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨15409498638939392,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(0,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR11RRR : native3View.lookup (334,259,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,259,1,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,259,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR12LL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨52714460266799616,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨14842959519180800,[0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4500174251947520,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,267,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨39641783907044096,[2, 5, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19473837455191808,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨12941972675692032,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) .done .done))

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR13LRL : native3View.lookup (334,272,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,272,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13LRR : native3View.lookup (334,272,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,272,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨39641783907044096,[2, 5, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19473837455191808,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨12941972675692032,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) .done .done))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR13RRL : native3View.lookup (334,272,2,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,272,2,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13RRR : native3View.lookup (334,272,3,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,272,3,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (334,272,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨40544369778217472,[2, 3, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨3286497631738624,[4, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨28226726627971840,[2, 5, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR14RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,276,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨40544369778217472,[2, 3, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨3286497631738624,[4, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨28226726627971840,[2, 5, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR15RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15RRL : native3View.lookup (334,276,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,276,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,276,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B002
