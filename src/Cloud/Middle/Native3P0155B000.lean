import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0155B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(17685594380071100,21222713256085320),(212227132560853208,226375608064910089),(-21757574346970227,-20397725950284588),(0,2152720621883097),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,8610882487532388)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(17685594380071100,21222713256085320),(212227132560853208,226375608064910089),(-21757574346970227,-20397725950284588),(0,2152720621883097),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(17685594380071100,21222713256085320),(212227132560853208,219301370312881648),(-21757574346970227,-20397725950284588),(0,2152720621883097),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 12, 1, 3, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(61310060517579817,66026219018932111),(17685594380071100,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-20397725950284588),(0,2152720621883097),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 12, 1, 9, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(17685594380071100,21222713256085320),(212227132560853208,226375608064910089),(-21757574346970227,-20397725950284588),(0,2152720621883097),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 6, 12, 1, 9, 10]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (155,371,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(0,10878787173485113),(0,17221764975064777)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(0,10878787173485113),(0,8610882487532388)]

def boxR01LL : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(198078657056796327,212227132560853208),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(0,10878787173485113),(0,8610882487532388)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(0,10878787173485113),(0,8610882487532388)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 9, 3, 10, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)) .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 9, 10]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (155,379,0,0) = some boxR01 := by native_decide
end FifthStrict.CloudMiddle.Native3P0155B000
