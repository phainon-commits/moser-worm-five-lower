import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0465B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,0)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def boxR00LL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,212227132560853208),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 9, 1, 3, 4]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 2, 12, 9, 1, 3, 4]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,212227132560853208),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR00RLL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,212227132560853208),(0,5439393586742556),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

theorem exactR00RLL : native3View.lookup (465,70,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(465,70,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

theorem exactR00RLR : native3View.lookup (465,70,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(465,70,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR00RRL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

theorem exactR00RRL : native3View.lookup (465,70,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(465,70,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

theorem exactR00RRR : native3View.lookup (465,70,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(465,70,3,0),boxR00RRR,exactR00RRR,hit⟩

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

theorem source_R00 : hybridView.lookup (465,70,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 12, 9, 1, 3, 4]⟩,(.cut 4 8 true (.side 9 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-8610882487532389,0)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,212227132560853208),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-8610882487532389,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 12, 9, 1, 3, 10]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 4 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-8610882487532389,0)]

def boxR01RRL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-8610882487532389,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 6]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-8610882487532389,0)]

theorem exactR01RRR : native3View.lookup (465,70,4,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(465,70,4,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (465,70,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,0)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR02RL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,212227132560853208),(10878787173485113,21757574346970226),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR02RLL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

theorem exactR02RLL : native3View.lookup (465,70,5,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(465,70,5,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 12, 9, 3, 4, 10]⟩,(.cut 2 7 true (.side 2 true) (.cut 3 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR02RRL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

theorem exactR02RRL : native3View.lookup (465,70,6,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(465,70,6,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 12, 9, 3, 4, 6, 10]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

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

theorem source_R02 : hybridView.lookup (465,70,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,0)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 9, 3, 4, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-8610882487532389,0)]

def boxR03RL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,212227132560853208),(10878787173485113,21757574346970226),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-8610882487532389,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 12, 9, 3, 10]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-8610882487532389,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 6]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (465,70,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 1, 10, 11, 0]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 3, 10]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (465,146,0,0) = some boxR04 := by native_decide
end FifthStrict.CloudMiddle.Native3P0465B000
