import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0260B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00L : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR00LL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨40041074511255552,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨32016519526672384,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR00LRL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR00LRL : native3View.lookup (260,187,6,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,187,6,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR00LRR : native3View.lookup (260,187,7,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,187,7,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 0 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00RL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨40041074511255552,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨32016519526672384,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00RRL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR00RRL : native3View.lookup (260,187,8,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,187,8,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (260,187,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR01L : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR01LL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨40041074511255552,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨32016519526672384,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR01LRL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR01LRL : native3View.lookup (260,187,9,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,187,9,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR01LRR : native3View.lookup (260,187,10,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,187,10,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01RL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨40041074511255552,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨32016519526672384,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01RRL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR01RRL : native3View.lookup (260,187,11,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,187,11,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (260,187,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR02L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR02RL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR02RRL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR02RRL : native3View.lookup (260,198,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,198,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR02RRR : native3View.lookup (260,198,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,198,1,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (260,198,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03RL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03RLL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR03RLL : native3View.lookup (260,198,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,198,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR03RLR : native3View.lookup (260,198,3,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,198,3,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03RRL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR03RRL : native3View.lookup (260,198,4,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,198,4,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR03RRR : native3View.lookup (260,198,5,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,198,5,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 3 hit with left | right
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

theorem source_R03 : hybridView.lookup (260,198,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR04L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR04RL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR04RLL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR04RLL : native3View.lookup (260,198,6,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,198,6,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR04RLR : native3View.lookup (260,198,7,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,198,7,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,0) (.branch (2,1) .done .done) .done)) .done)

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

theorem source_R04 : hybridView.lookup (260,198,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR05LL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR05LLL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR05LLL : native3View.lookup (260,198,8,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,198,8,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR05LLR : native3View.lookup (260,198,9,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,198,9,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR05LRL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR05LRL : native3View.lookup (260,198,10,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,198,10,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR05LRR : native3View.lookup (260,198,11,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,198,11,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RLL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR05RLL : native3View.lookup (260,198,12,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,198,12,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR05RLR : native3View.lookup (260,198,13,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,198,13,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)) .done)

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

theorem source_R05 : hybridView.lookup (260,198,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR06L : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR06LL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR06LRL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195)]

theorem exactR06LRR : native3View.lookup (260,268,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,268,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (260,268,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR07LL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 0, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (260,268,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08LL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR08LRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR08LRL : native3View.lookup (260,299,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,299,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR08LRR : native3View.lookup (260,299,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,299,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨8217396873945088,[4, 0, 2, 8, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5663392207926016,[3, 1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20246519686192128,[2, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨19744465206436096,[2, 3, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18185820063428608,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,3) .done .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (260,299,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09LL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR09LRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR09LRL : native3View.lookup (260,299,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,299,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR09LRR : native3View.lookup (260,299,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,299,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨8217396873945088,[4, 0, 2, 8, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5663392207926016,[3, 1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20246519686192128,[2, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨19744465206436096,[2, 3, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18185820063428608,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,3) .done .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (260,299,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10LL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR10LLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

theorem exactR10LLL : native3View.lookup (260,299,4,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,299,4,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

theorem exactR10LLR : native3View.lookup (260,299,5,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,299,5,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR10LRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR10LRL : native3View.lookup (260,299,6,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,299,6,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 11, 6, 4, 0]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (1,0) (.branch (2,3) .done .done) .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨8217396873945088,[4, 0, 2, 8, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5663392207926016,[3, 1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20246519686192128,[2, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨19744465206436096,[2, 3, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18185820063428608,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,3) .done .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (260,299,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11LL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR11LLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR11LLL : native3View.lookup (260,299,7,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,299,7,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR11LLR : native3View.lookup (260,299,8,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,299,8,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11LRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR11LRL : native3View.lookup (260,299,9,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,299,9,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨8217396873945088,[4, 0, 2, 8, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5663392207926016,[3, 1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20246519686192128,[2, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨19744465206436096,[2, 3, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18185820063428608,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,3) .done .done))

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (260,299,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR12L : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR12LL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR12LRL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR12LRR : native3View.lookup (260,300,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR12RL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR12RRL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR12RRR : native3View.lookup (260,300,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (260,300,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13L : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13LL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13LRL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR13LRR : native3View.lookup (260,300,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13RL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13RRL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR13RRL : native3View.lookup (260,300,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR13RRR : native3View.lookup (260,300,4,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,4,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (260,300,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR14L : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR14LL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR14LLL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

theorem exactR14LLL : native3View.lookup (260,300,5,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,5,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

theorem exactR14LLR : native3View.lookup (260,300,6,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,6,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR14LRL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR14LRL : native3View.lookup (260,300,7,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,7,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 0]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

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

def boxR14R : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR14RL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR14RRL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR14RRL : native3View.lookup (260,300,8,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,8,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (260,300,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15LL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR15LLL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR15LLL : native3View.lookup (260,300,9,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,9,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR15LLR : native3View.lookup (260,300,10,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,10,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15LRL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR15LRL : native3View.lookup (260,300,11,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,11,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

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

def boxR15R : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15RL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR15RLL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR15RLL : native3View.lookup (260,300,12,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,12,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR15RLR : native3View.lookup (260,300,13,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,13,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15RRL : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR15RRL : native3View.lookup (260,300,14,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(260,300,14,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (0,0) .done .done) .done) .done)

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (260,300,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0260B001
