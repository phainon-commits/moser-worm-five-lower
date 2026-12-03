import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0898B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR00LL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 6, 1, 8, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 9, 8, 4, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (1,3) (.branch (1,0) (.branch (2,3) .done .done) .done) .done) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (898,136,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-12238635570170754,-10878787173485114),(0,2152720621883097)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-32636361520455340,-27196967933712784),(-8610882487532389,0),(-12238635570170754,-10878787173485114),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(-8610882487532389,0),(-12238635570170754,-10878787173485114),(0,2152720621883097)]

def boxR01RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-12238635570170754,-10878787173485114),(0,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (898,214,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-12238635570170754,-10878787173485114),(0,2152720621883097)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-32636361520455340,-27196967933712784),(-8610882487532389,0),(-12238635570170754,-10878787173485114),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 8, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(-8610882487532389,0),(-12238635570170754,-10878787173485114),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 8, 10, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (898,214,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(367860363105478894,371397481981493114),(219301370312881648,226375608064910089),(-24477271140341506,-23117422743655867),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(367860363105478894,371397481981493114),(219301370312881648,226375608064910089),(-24477271140341506,-23117422743655867),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 7, 1, 9, 8, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,75458536021636699),(367860363105478894,371397481981493114),(219301370312881648,226375608064910089),(-24477271140341506,-23117422743655867),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 9, 8, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (898,328,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR04L : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR04LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨1710351440251136,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨13959472734211328,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨41691190306006016,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14696579557459456,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR04LRL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 10, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR04LRR : native3View.lookup (898,403,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,403,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (898,403,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR05L : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR05LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR05LLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨1710351440251136,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨13959472734211328,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨41691190306006016,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14696579557459456,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 8, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done)

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR05RL : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR05RLL : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨1710351440251136,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨13959472734211328,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨41691190306006016,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14696579557459456,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR05RRL : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨1710351440251136,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨13959472734211328,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨41691190306006016,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14696579557459456,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (898,403,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(367860363105478894,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR06LL : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨1710351440251136,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨13959472734211328,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨41691190306006016,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14696579557459456,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR06RL : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨1710351440251136,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨13959472734211328,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨41691190306006016,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14696579557459456,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (898,403,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(367860363105478894,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR07LL : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR07LLL : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨1710351440251136,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨13959472734211328,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨41691190306006016,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14696579557459456,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 1, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR07LRL : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨1710351440251136,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨13959472734211328,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨41691190306006016,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14696579557459456,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR07LRR : native3View.lookup (898,403,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,403,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR07RL : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR07RLL : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨1710351440251136,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨13959472734211328,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨41691190306006016,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14696579557459456,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR07RRL : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨1710351440251136,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨13959472734211328,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨41691190306006016,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14696579557459456,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR07RRR : native3View.lookup (898,403,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,403,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (898,403,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 8, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (898,404,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,404,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (898,404,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR09LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (898,404,1,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,404,1,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR09LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 8, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR09RLL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR09RLL : native3View.lookup (898,404,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,404,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR09RRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (898,404,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(367860363105478894,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR10LL : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR10LLL : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (898,404,3,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,404,3,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 1, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR10LRL : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 7, 1, 10]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR10LRR : native3View.lookup (898,404,4,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,404,4,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR10RLL : Box := [(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR10RLL : native3View.lookup (898,404,5,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,404,5,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR10RRL : Box := [(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR10RRL : native3View.lookup (898,404,6,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,404,6,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (898,404,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR11LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨43265713241060096,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14238888491252992,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨14552992305614848,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (898,406,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR12L : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR12LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR12LLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨43265713241060096,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14238888491252992,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨14552992305614848,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR12LLR : native3View.lookup (898,406,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,406,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR12LRL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨43265713241060096,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14238888491252992,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨14552992305614848,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done .done))

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR12RL : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR12RRL : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨43265713241060096,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14238888491252992,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨14552992305614848,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (898,406,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(367860363105478894,396157314113592655),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR13L : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR13LL : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR13LLL : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨43265713241060096,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14238888491252992,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨14552992305614848,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR13LRL : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨43265713241060096,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14238888491252992,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨14552992305614848,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR13LRR : native3View.lookup (898,406,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,406,1,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR13RL : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR13RLL : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨43265713241060096,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14238888491252992,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨14552992305614848,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR13RRL : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨43265713241060096,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨14238888491252992,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨14552992305614848,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR13RRR : native3View.lookup (898,406,2,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,406,2,0),boxR13RRR,exactR13RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (898,406,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(0,2152720621883097)]

def boxR14L : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR14RL : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR14RLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

theorem exactR14RLR : native3View.lookup (898,649,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,649,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR14RRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

theorem exactR14RRL : native3View.lookup (898,649,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,649,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

theorem exactR14RRR : native3View.lookup (898,649,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,649,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (898,649,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(0,2152720621883097)]

def boxR15L : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR15RL : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR15RLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done))

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

theorem exactR15RLR : native3View.lookup (898,649,3,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,649,3,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR15RRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

theorem exactR15RRL : native3View.lookup (898,649,4,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,649,4,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

theorem exactR15RRR : native3View.lookup (898,649,5,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,649,5,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (898,649,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0898B000
