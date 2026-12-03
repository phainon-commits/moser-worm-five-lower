import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0399B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR00LL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 2, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR00LRL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR00LRL : native3View.lookup (399,603,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(399,603,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR00LRR : native3View.lookup (399,603,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(399,603,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 2, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR00RRL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR00RRL : native3View.lookup (399,603,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(399,603,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR00RRR : native3View.lookup (399,603,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(399,603,3,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (399,603,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR01LL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 2, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR01LRL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR01LRL : native3View.lookup (399,603,4,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(399,603,4,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR01LRR : native3View.lookup (399,603,5,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(399,603,5,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 4 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 2, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR01RRL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR01RRL : native3View.lookup (399,603,6,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(399,603,6,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR01RRR : native3View.lookup (399,603,7,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(399,603,7,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 4 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (399,603,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR02LL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 8, 12, 1, 3, 4, 6]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR02LRL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,25832647462597165),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR02LRL : native3View.lookup (399,603,8,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(399,603,8,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(25832647462597165,34443529950129554),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 4 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR02RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR02RRL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,25832647462597165),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR02RRL : native3View.lookup (399,603,9,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(399,603,9,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(25832647462597165,34443529950129554),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (399,603,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR03LL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR03LLL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 3, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR03LRL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 10, 11]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 4 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR03RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR03RLL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 3, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR03RRL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 10, 11]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR03RRR : native3View.lookup (399,603,10,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(399,603,10,0),boxR03RRR,exactR03RRR,hit⟩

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

theorem source_R03 : hybridView.lookup (399,603,3,0) = some boxR03 := by native_decide
end FifthStrict.CloudMiddle.Native3P0399B000
