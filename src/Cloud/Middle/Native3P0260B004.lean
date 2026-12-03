import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0260B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR00L : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR00RL : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR00RRL : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR00RRL : native3View.lookup (260,329,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,329,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR00RRR : native3View.lookup (260,329,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,329,1,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (260,329,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR01L : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01RL : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01RLL : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01RRL : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR01RRL : native3View.lookup (260,329,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,329,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR01RRR : native3View.lookup (260,329,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,329,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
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

theorem source_R01 : hybridView.lookup (260,329,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR02L : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR02LL : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR02LLL : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR02LRL : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR02LRL : native3View.lookup (260,329,4,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,329,4,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(21222713256085320,28296951008113761),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR02LRR : native3View.lookup (260,329,5,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,329,5,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02RL : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02RLL : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR02RLL : native3View.lookup (260,329,6,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,329,6,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (0,3) .done .done) .done) .done)

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (260,329,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(0,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(0,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(0,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR03RL : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR03RRL : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR03RRR : native3View.lookup (260,333,0,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,333,0,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (260,333,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(0,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04L : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(0,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(0,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04RL : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04RRL : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR04RRL : native3View.lookup (260,333,1,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,333,1,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR04RRR : native3View.lookup (260,333,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,333,2,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : hybridView.lookup (260,333,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05L : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR05LL : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR05LRL : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

theorem exactR05LRL : native3View.lookup (260,333,3,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,333,3,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR05LRR : native3View.lookup (260,333,4,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,333,4,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RL : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RLL : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR05RLL : native3View.lookup (260,333,5,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,333,5,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR05RLR : native3View.lookup (260,333,6,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,333,6,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R05 : hybridView.lookup (260,333,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR06L : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR06RL : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR06RRL : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨27661477637602560,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27515896456269824,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨9430427216564480,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨7449792727491072,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,2) (.branch (0,0) .done .done) .done)) .done))

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR06RRR : native3View.lookup (260,335,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,335,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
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

theorem source_R06 : hybridView.lookup (260,335,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07L : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07RL : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07RLL : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨27661477637602560,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27515896456269824,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨9430427216564480,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨7449792727491072,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,2) (.branch (0,0) .done .done) .done)) .done))

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR07RLR : native3View.lookup (260,335,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,335,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07RRL : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨27661477637602560,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27515896456269824,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨9430427216564480,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨7449792727491072,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,2) (.branch (0,0) .done .done) .done)) .done))

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR07RRR : native3View.lookup (260,335,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,335,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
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

theorem source_R07 : hybridView.lookup (260,335,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR08L : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR08LL : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR08LRL : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨27661477637602560,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27515896456269824,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨9430427216564480,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨7449792727491072,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,2) (.branch (0,0) .done .done) .done)) .done))

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR08LRR : native3View.lookup (260,335,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,335,3,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08RL : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08RLL : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨27661477637602560,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27515896456269824,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨9430427216564480,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨7449792727491072,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,2) (.branch (0,0) .done .done) .done)) .done))

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (0,3) .done .done) .done) .done)

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (260,335,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR09L : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 4, 7]⟩,(.cut 3 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR09RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR09RRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR09RRL : native3View.lookup (260,476,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,476,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR09RRR : native3View.lookup (260,476,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,476,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (260,476,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR10L : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR10LL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR10LLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR10LLR : native3View.lookup (260,480,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,480,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨36406884878179072,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨26614685588234752,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨7288251281381632,[0, 2, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1747772290132480,[2, 1, 6, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR10RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR10RLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR10RLR : native3View.lookup (260,480,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,480,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨36406884878179072,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨26614685588234752,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨7288251281381632,[0, 2, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1747772290132480,[2, 1, 6, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (260,480,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11LL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11LLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR11LLR : native3View.lookup (260,491,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,491,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11LRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR11LRR : native3View.lookup (260,491,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,491,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨27132158137563136,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨25943228679781888,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18982207220582912,[0, 2, 1, 4]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (260,491,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12L : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12LL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12LLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 4, 7]⟩,(.cut 3 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] (.branch (0,0) .done .done)

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (2,1) (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done) .done)

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12LRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR12LRL : native3View.lookup (260,491,2,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,491,2,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR12LRR : native3View.lookup (260,491,3,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,491,3,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,28296951008113761),(-5439393586742557,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨27132158137563136,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨25943228679781888,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18982207220582912,[0, 2, 1, 4]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (260,491,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13L : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13LL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13LLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR13LLL : native3View.lookup (260,494,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,494,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨36534637577746432,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨26455225248519680,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨7313825943411712,[0, 2, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1753905268250112,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13LRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR13LRL : native3View.lookup (260,494,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,494,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨36534637577746432,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨26455225248519680,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨7313825943411712,[0, 2, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1753905268250112,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13RLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR13RLL : native3View.lookup (260,494,2,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,494,2,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨36534637577746432,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨26455225248519680,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨7313825943411712,[0, 2, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1753905268250112,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13RRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR13RRL : native3View.lookup (260,494,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,494,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨36534637577746432,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨26455225248519680,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨7313825943411712,[0, 2, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1753905268250112,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (260,494,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR14L : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR14LL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR14RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR14RLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR14RLL : native3View.lookup (260,494,4,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,494,4,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨36534637577746432,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨26455225248519680,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨7313825943411712,[0, 2, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1753905268250112,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(21222713256085320,28296951008113761),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR14RRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(21222713256085320,28296951008113761),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR14RRL : native3View.lookup (260,494,5,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,494,5,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(21222713256085320,28296951008113761),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨36534637577746432,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨26455225248519680,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨7313825943411712,[0, 2, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1753905268250112,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (260,494,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15L : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15LL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) (.branch (2,1) (.branch (0,3) .done .done) .done) .done) .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done) .done)

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (260,494,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0260B004
