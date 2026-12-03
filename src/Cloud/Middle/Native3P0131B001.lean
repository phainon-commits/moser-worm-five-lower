import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0131B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,61310060517579817),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR00L : Box := [(58951981266903670,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR00LL : Box := [(58951981266903670,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨12885502706270208,[4, 11, 2, 1, 10]⟩,.terminal⟩,⟨⟨59172091331657728,[4, 11, 2, 1]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(58951981266903670,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR00LRL : Box := [(58951981266903670,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR00LRL : native3View.lookup (131,786,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,786,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(58951981266903670,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR00LRR : native3View.lookup (131,786,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,786,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR00RL : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨12885502706270208,[4, 11, 2, 1, 10]⟩,.terminal⟩,⟨⟨59172091331657728,[4, 11, 2, 1]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 2, 1, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (131,786,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(0,7074237752028440),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 5, 2, 6, 1, 8]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 7, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (131,823,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR02LL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR02LRL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR02LRL : native3View.lookup (131,823,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,823,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 1, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR02RL : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR02RRL : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR02RRL : native3View.lookup (131,823,1,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,823,1,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR02RRR : native3View.lookup (131,823,2,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,823,2,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (131,823,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(56593902016227524,58951981266903670),(0,7074237752028440),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 5, 2, 6, 1, 9, 10]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 2 6 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (131,835,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,835,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 2, 1, 7, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (131,835,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR04LLL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR04LLR : native3View.lookup (131,835,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,835,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR04LRL : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (131,835,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,835,2,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 2, 1, 7, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (131,835,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05L : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 2, 6, 12, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 1, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (131,996,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LL : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LLL : Box := [(56593902016227524,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (131,996,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,996,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(56593902016227524,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (131,996,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,996,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 2, 12, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06RL : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 1, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 12, 1, 7]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (131,996,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR07LL : Box := [(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 6, 1, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR07LRL : Box := [(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR07LRL : native3View.lookup (131,1004,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1004,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR07LRR : native3View.lookup (131,1004,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1004,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR07RL : Box := [(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 6, 1, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR07RRL : Box := [(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR07RRL : native3View.lookup (131,1004,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1004,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR07RRR : native3View.lookup (131,1004,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1004,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (131,1004,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 10]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR08RL : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 12, 1, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR08RRL : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-7534522176590841),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR08RRL : native3View.lookup (131,1008,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1008,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-7534522176590841,-6458161865649292),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR08RRR : native3View.lookup (131,1008,1,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1008,1,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (131,1008,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 10]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR09RLL : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-7534522176590841),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 10]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-7534522176590841,-6458161865649292),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR09RLR : native3View.lookup (131,1008,2,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1008,2,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 4 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR09RRL : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR09RRL : native3View.lookup (131,1008,3,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1008,3,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR09RRR : native3View.lookup (131,1008,4,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1008,4,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (131,1008,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 6, 1, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10RL : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10RLL : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR10RLL : native3View.lookup (131,1008,5,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1008,5,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-7534522176590841,-6458161865649292),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR10RLR : native3View.lookup (131,1008,6,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1008,6,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 4 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 6, 1, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (131,1008,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(56593902016227524,61310060517579817),(0,7074237752028440),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 2, 6, 1, 9, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR11LRL : native3View.lookup (131,1023,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1023,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR11LRR : native3View.lookup (131,1023,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1023,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 2, 1, 9, 7, 8]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (131,1023,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12LLL : Box := [(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR12LLL : native3View.lookup (131,1023,2,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1023,2,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR12LLR : native3View.lookup (131,1023,3,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1023,3,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR12LRL : native3View.lookup (131,1023,4,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1023,4,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR12LRR : native3View.lookup (131,1023,5,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1023,5,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 9, 7, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (131,1023,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 1, 9, 7, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 7, 8, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (131,1023,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 9, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(66026219018932111,70742377520284405),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 6, 1, 9, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 9, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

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

def boxR14R : Box := [(66026219018932111,70742377520284405),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 9, 7, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(66026219018932111,70742377520284405),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14RRL : Box := [(66026219018932111,70742377520284405),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR14RRL : native3View.lookup (131,1079,0,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1079,0,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(66026219018932111,70742377520284405),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 7]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (131,1079,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 10]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(212227132560853208,219301370312881648),(-32636361520455340,-27196967933712784),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 4, 11, 0, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR15RLR : native3View.lookup (131,1255,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1255,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-32636361520455340,-27196967933712784),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 4, 11, 0, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (131,1255,1,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,1255,1,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 3 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (131,1255,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0131B001
