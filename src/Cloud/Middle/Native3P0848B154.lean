import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B154
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(0,28296951008113761),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(0,21757574346970226),(-17221764975064777,0)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(0,28296951008113761),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,0)]

def boxR00LL : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(0,28296951008113761),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(0,28296951008113761),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0)]

def boxR00LRL : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(0,14148475504056880),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0)]

theorem exactR00LRL : native3View.lookup (848,4339,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4339,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(14148475504056880,28296951008113761),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(0,28296951008113761),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 8]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (848,4339,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(0,28296951008113761),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(0,21757574346970226),(-17221764975064777,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(0,28296951008113761),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(0,28296951008113761),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 8]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (848,4339,1,0) = some boxR01 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B154
