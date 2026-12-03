import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0906B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00LL : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨34815084949667584,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨5998975801578752,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨28138270821427968,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨3105262465253632,[6, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 1, 8, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (0,3) .done .done) .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨34815084949667584,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨5998975801578752,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨28138270821427968,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨3105262465253632,[6, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (906,205,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR01LL : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨34815084949667584,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨5998975801578752,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨28138270821427968,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨3105262465253632,[6, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR01LRL : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨34815084949667584,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨5998975801578752,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨28138270821427968,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨3105262465253632,[6, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨34815084949667584,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨5998975801578752,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨28138270821427968,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨3105262465253632,[6, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (906,205,1,0) = some boxR01 := by native_decide
end FifthStrict.CloudMiddle.Native3P0906B001
