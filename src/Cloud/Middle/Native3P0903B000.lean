import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0903B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,17221764975064777)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨49146701990584064,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨4545392592063488,[2, 6, 1, 8]⟩,.terminal⟩,⟨⟨18365499455280384,[2, 3, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,17221764975064777)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-32636361520455340,-27196967933712784),(0,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,17221764975064777)]

def boxR00RLL : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-32636361520455340,-27196967933712784),(0,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

theorem exactR00RLL : native3View.lookup (903,20,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(903,20,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-32636361520455340,-27196967933712784),(0,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨49146701990584064,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨4545392592063488,[2, 6, 1, 8]⟩,.terminal⟩,⟨⟨18365499455280384,[2, 3, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 9, 10, 11]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (903,20,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01LL : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 8, 11]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01LRL : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨45194942048873216,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨10180343988287488,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨16682308000767232,[2, 3, 1, 4, 11]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR01LRR : native3View.lookup (903,43,0,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(903,43,0,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 9, 8, 11]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (903,43,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 8, 4, 11]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02RL : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 8, 4, 11]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 7, 8, 4, 11]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (903,43,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-2719696793371279,0),(8610882487532388,17221764975064777)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-2719696793371279,0),(12916323731298582,17221764975064777)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 9, 10, 11]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (903,103,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(8610882487532388,17221764975064777)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(12916323731298582,17221764975064777)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 9, 10, 11]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (903,103,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(8610882487532388,17221764975064777)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 8, 0]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(12916323731298582,17221764975064777)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 9, 10, 11]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (903,103,2,0) = some boxR05 := by native_decide
end FifthStrict.CloudMiddle.Native3P0903B000
