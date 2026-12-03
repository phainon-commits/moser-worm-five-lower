import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0193B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 5, 12, 1, 7, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR00LLR : native3View.lookup (193,182,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,182,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR00LRL : native3View.lookup (193,182,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,182,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR00LRR : native3View.lookup (193,182,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,182,2,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR00RLL : native3View.lookup (193,182,3,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,182,3,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR00RLR : native3View.lookup (193,182,4,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,182,4,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00RRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 5, 12, 1, 3, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR00RRR : native3View.lookup (193,182,5,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,182,5,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (193,182,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 5, 2, 1, 3, 4, 10]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (193,188,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR02LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR02LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 5, 12, 9, 1, 3, 4, 10]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (2,3) .done .done) .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 5, 2, 1, 3, 7, 10]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (193,188,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 1, 3, 7, 10, 11]⟩,(.cut 1 7 true (.side 2 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 9, 1, 4, 7, 10, 11]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 3 6 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (193,188,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR04LLL : native3View.lookup (193,188,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,188,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR04LLR : native3View.lookup (193,188,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,188,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) .done (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)) .done)

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 3, 7]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (193,188,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 12, 1, 3, 7, 10]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,1) .done (.branch (0,0) (.branch (0,1) .done .done) .done)) .done)

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR05LLR : native3View.lookup (193,204,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,204,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4305441243766195,0),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4305441243766195,0),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 12, 1, 3, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4305441243766195,0),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 3, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,3) (.branch (0,1) (.branch (2,0) (.branch (0,0) (.branch (1,0) .done .done) .done) .done) .done) .done))

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 3, 7]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (193,204,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 7]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR06RL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 7, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 7, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (193,259,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR07L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR07LL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR07LLL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR07LLL : native3View.lookup (193,259,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,259,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR07LLR : native3View.lookup (193,259,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,259,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07LRL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR07LRL : native3View.lookup (193,259,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,259,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 3, 10]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 9, 3, 7, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (193,259,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR08L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 2, 1, 10]⟩,.terminal⟩] (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 12, 9, 1, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (193,337,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR09L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 2, 1, 10]⟩,.terminal⟩] (.branch (2,1) (.branch (0,1) .done .done) .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 2, 1, 3, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (0,3) (.branch (1,0) .done (.branch (2,0) .done (.branch (0,0) (.branch (1,3) (.branch (0,1) .done .done) .done) .done))) .done))) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (193,337,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR10L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 10, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (193,337,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR11L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR11RL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 11, 0, 12, 9, 1]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR11RRL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

theorem exactR11RRL : native3View.lookup (193,337,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,337,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 2, 9, 1, 7, 10]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done)

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (193,337,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR12L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR12RL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 11, 0, 12, 9, 1]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR12RRL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

theorem exactR12RRL : native3View.lookup (193,337,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,337,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

theorem exactR12RRR : native3View.lookup (193,337,2,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,337,2,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (193,337,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR13L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR13RL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 11, 0, 12, 9, 1]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR13RRL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

theorem exactR13RRL : native3View.lookup (193,337,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,337,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

theorem exactR13RRR : native3View.lookup (193,337,4,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,337,4,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (193,337,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR14L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR14RL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 11, 0, 12, 9, 1]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR14RRL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

theorem exactR14RRL : native3View.lookup (193,337,5,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,337,5,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

theorem exactR14RRR : native3View.lookup (193,337,6,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,337,6,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (193,337,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR15L : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR15LL : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 2, 5, 1, 7, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR15LRL : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 6, 7, 10]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR15LRR : native3View.lookup (193,368,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(193,368,0,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨37242852710849536,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1217020249623040,[0, 8, 2, 1, 7]⟩,.terminal⟩,⟨⟨32768352603800320,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨829368473655040,[0, 8, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (193,368,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0193B000
