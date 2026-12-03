import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0241B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,10878787173485113),(-8610882487532389,0)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,0)]

def boxR00LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR00LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 1, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 1, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 1, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR00RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 9, 1, 10]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

theorem exactR00RLR : native3View.lookup (241,147,3,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,147,3,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 4 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 10]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (241,147,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(0,10878787173485113),(-8610882487532389,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,0)]

def boxR01LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR01LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR01LLL : native3View.lookup (241,147,4,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,147,4,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR01LLR : native3View.lookup (241,147,5,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,147,5,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR01RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

theorem exactR01RLL : native3View.lookup (241,147,6,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,147,6,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

theorem exactR01RLR : native3View.lookup (241,147,7,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,147,7,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 4 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (241,147,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,10878787173485113),(-8610882487532389,0)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,0)]

def boxR02LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR02LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR02LLR : native3View.lookup (241,147,8,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,147,8,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 4 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR02RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR02RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 9, 1]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

theorem exactR02RLR : native3View.lookup (241,147,9,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,147,9,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 4 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (241,147,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-8610882487532389,0)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-8610882487532389,0)]

def boxR03LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]

def boxR03LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]

theorem exactR03LLL : native3View.lookup (241,153,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,153,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 9, 1, 3, 4, 10]⟩,(.cut 2 7 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))) .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-8610882487532389,0)]

def boxR03RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]

def boxR03RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]

theorem exactR03RLL : native3View.lookup (241,153,1,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,153,1,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 9, 1, 3, 4, 10]⟩,(.cut 2 7 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR03RRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 9, 1, 3, 4]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (241,153,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 9, 1, 7]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (241,155,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR05LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 9, 3, 1, 7]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 5, 12, 9, 3, 1, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389)]

def boxR05RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 9, 3, 1, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (241,155,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-8610882487532389,0)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]

def boxR06LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR06LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 1, 7, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR06LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR06LRR : native3View.lookup (241,158,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,158,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR06RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 1, 7, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR06RRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 1, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (241,158,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-8610882487532389,0)]

def boxR07L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]

def boxR07LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR07LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR07LLL : native3View.lookup (241,158,1,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,158,1,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR07LLR : native3View.lookup (241,158,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,158,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 4 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR07LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR07LRR : native3View.lookup (241,158,3,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,158,3,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 4 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR07RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 7]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 1, 10]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (241,158,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-8610882487532389,0)]

def boxR08L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]

def boxR08LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR08LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 3, 1, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR08LRR : native3View.lookup (241,158,4,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,158,4,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 4 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR08RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (241,158,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-8610882487532389,0)]

def boxR09L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]

def boxR09LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR09LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 7]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR09LLR : native3View.lookup (241,158,5,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,158,5,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 4 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR09LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 10]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR09LRR : native3View.lookup (241,158,6,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,158,6,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 4 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR09RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR09RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 7, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 7]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 4 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR09RRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR09RRR : native3View.lookup (241,158,7,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,158,7,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (241,158,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def boxR10L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR10LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 9, 1, 7, 10]⟩,(.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR10LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-12916323731298583)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 9, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

theorem exactR10LRR : native3View.lookup (241,178,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,178,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 9, 1, 7, 10]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (241,178,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def boxR11L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR11LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR11LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-12916323731298583)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 9, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

theorem exactR11LRR : native3View.lookup (241,178,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,178,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (241,178,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def boxR12L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR12LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR12LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-12916323731298583)]

theorem exactR12LRL : native3View.lookup (241,178,2,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,178,2,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

theorem exactR12LRR : native3View.lookup (241,178,3,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,178,3,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 9, 1, 7]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (241,178,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def boxR13L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR13LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 5, 12, 9, 1, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR13LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-12916323731298583)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 5, 12, 9, 1, 7, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

theorem exactR13LRR : native3View.lookup (241,178,4,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,178,4,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 7]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (241,178,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def boxR14L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR14LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 7]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR14LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-12916323731298583)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 5, 12, 9, 3, 1, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

theorem exactR14LRR : native3View.lookup (241,178,5,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(241,178,5,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 7]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (241,178,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def boxR15L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR15LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 5, 9, 3, 1, 7]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR15LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-12916323731298583)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 5, 9, 1]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 9, 1, 7]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (241,178,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0241B001
