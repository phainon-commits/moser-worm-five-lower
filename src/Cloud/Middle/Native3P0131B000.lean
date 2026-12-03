import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0131B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-27196967933712784,-21757574346970227),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00L : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 1, 4, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00RL : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 1, 4, 10, 8]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done)))

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (131,195,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR01L : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR01LL : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR01LRL : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 12, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done .done)))

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR01LRR : native3View.lookup (131,248,0,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,248,0,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR01RL : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR01RRL : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 12, 1, 4, 11]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done (.branch (1,3) .done (.branch (1,0) (.branch (0,1) .done .done) .done)))))

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 4, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) (.branch (2,3) .done .done) .done))))

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (131,248,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR02L : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR02LL : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR02LRL : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 12, 1, 4, 8, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR02LRR : native3View.lookup (131,248,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,248,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR02RL : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR02RRL : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 12, 1, 4, 10, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (1,3) .done .done)))

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 4, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (2,3) .done .done)))

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (131,248,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LL : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LRL : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03LRL : native3View.lookup (131,248,2,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,248,2,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR03LRR : native3View.lookup (131,248,3,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,248,3,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR03RL : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR03RRL : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03RRL : native3View.lookup (131,248,4,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,248,4,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR03RRR : native3View.lookup (131,248,5,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,248,5,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (131,248,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LL : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LRL : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04LRL : native3View.lookup (131,248,6,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,248,6,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR04LRR : native3View.lookup (131,248,7,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,248,7,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR04RL : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 1, 4, 10, 11]⟩,(.cut 1 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR04RRL : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4, 10, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (0,0) (.branch (2,0) .done .done) .done)))

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR04RRR : native3View.lookup (131,248,8,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,248,8,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (131,248,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(28296951008113761,56593902016227522),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-6458161865649292,-4305441243766195),(-32636361520455340,-21757574346970227),(-17221764975064777,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(28296951008113761,56593902016227522),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-6458161865649292,-4305441243766195),(-32636361520455340,-21757574346970227),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,66026219018932111),(28296951008113761,56593902016227522),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-6458161865649292,-4305441243766195),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-6458161865649292,-4305441243766195),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 1, 7, 10, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(61310060517579817,66026219018932111),(42445426512170641,56593902016227522),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-6458161865649292,-4305441243766195),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 12, 1, 7, 10, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (131,590,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 10]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,0) .done (.branch (1,3) .done .done)))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR06RLL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(212227132560853208,219301370312881648),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 12, 1, 7, 8, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR06RRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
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

theorem source_R06 : hybridView.lookup (131,605,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 10]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 7, 10]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (131,605,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-32636361520455340,-21757574346970227),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-32636361520455340,-27196967933712784),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 10, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08RL : Box := [(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 9, 10, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08RRL : Box := [(56593902016227524,61310060517579817),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08RRL : native3View.lookup (131,714,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,714,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(56593902016227524,61310060517579817),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 10, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (131,714,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 10, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,0) .done .done) .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (131,717,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 5, 6, 1, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR10RL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR10RLL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 10, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR10RRL : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR10RRR : native3View.lookup (131,780,0,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,780,0,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (131,780,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨12885502706269440,[4, 11, 2, 1, 10]⟩,.terminal⟩,⟨⟨59172091331658496,[4, 11, 2, 1]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11RL : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11RLL : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 5, 6, 1, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR11RLR : native3View.lookup (131,783,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,783,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11RRL : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 2, 5, 6, 1, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR11RRR : native3View.lookup (131,783,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,783,1,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (131,783,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR12L : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨12885502706269440,[4, 11, 2, 1, 10]⟩,.terminal⟩,⟨⟨59172091331658496,[4, 11, 2, 1]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 2, 5, 6, 1, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (131,783,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR13L : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR13LL : Box := [(56593902016227524,58951981266903670),(0,7074237752028440),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 5, 2, 6, 1, 8]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR13LRL : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR13LRR : native3View.lookup (131,784,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,784,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 2, 1, 7, 8]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (131,784,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR14L : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR14LL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR14LLL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR14LLR : native3View.lookup (131,784,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,784,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 2, 1, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (2,1) (.branch (1,3) (.branch (0,0) .done (.branch (1,0) .done .done)) .done) .done))) .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 2, 1, 7, 8]⟩,(.cut 1 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (131,784,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 2, 6, 1, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 2, 1, 7, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (131,784,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0131B000
