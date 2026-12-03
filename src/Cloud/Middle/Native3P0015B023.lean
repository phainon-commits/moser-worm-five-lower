import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0015B023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-21757574346970227,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨46073337952603904,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14324938675439616,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9141425765598208,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2517891644286208,[0, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00RL : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (15,6636,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-21757574346970227,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨46073337952603904,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14324938675439616,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9141425765598208,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2517891644286208,[0, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01RL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01RLL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 4 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01RRL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR01RRR : native3View.lookup (15,6636,0,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,6636,0,0),boxR01RRR,exactR01RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (15,6636,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨46073337952603904,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14324938675439616,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9141425765598208,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2517891644286208,[0, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02RL : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02RLL : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR02RLL : native3View.lookup (15,6636,1,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,6636,1,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR02RLR : native3View.lookup (15,6636,2,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,6636,2,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 4 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02RRL : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR02RRL : native3View.lookup (15,6636,3,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,6636,3,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR02RRR : native3View.lookup (15,6636,4,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,6636,4,0),boxR02RRR,exactR02RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (15,6636,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR03L : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨46073337952603904,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14324938675439616,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9141425765598208,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2517891644286208,[0, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR03RL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR03RLL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR03RLL : native3View.lookup (15,6636,5,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,6636,5,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR03RLR : native3View.lookup (15,6636,6,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,6636,6,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR03RRL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR03RRL : native3View.lookup (15,6636,7,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,6636,7,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR03RRR : native3View.lookup (15,6636,8,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,6636,8,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (15,6636,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨46073337952603904,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14324938675439616,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9141425765598208,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2517891644286208,[0, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04RL : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04RLL : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 8]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR04RLR : native3View.lookup (15,6636,9,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,6636,9,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 4 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04RRL : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 7, 8, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR04RRR : native3View.lookup (15,6636,10,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,6636,10,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (15,6636,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨46073337952603904,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14324938675439616,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9141425765598208,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2517891644286208,[0, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05RL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 7, 8]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05RRL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 7, 12, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(17221764975064777,34443529950129554),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR05RRR : native3View.lookup (15,6636,11,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,6636,11,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (15,6636,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR06L : Box := [(0,4716158501352293),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR06RL : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (15,6686,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def boxR07L : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def boxR07LL : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 4, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (15,6730,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def boxR08L : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def boxR08RL : Box := [(0,2358079250676146),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,2358079250676146),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def boxR08RRL : Box := [(0,2358079250676146),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,2358079250676146),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (15,6730,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(106113566280426603,113187804032455044),(10611356628042660,12379916066049770),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def boxR09L : Box := [(2358079250676146,4716158501352293),(106113566280426603,113187804032455044),(10611356628042660,12379916066049770),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(2358079250676146,4716158501352293),(106113566280426603,113187804032455044),(10611356628042660,12379916066049770),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4, 7]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (15,6735,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR10L : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR10LL : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR10LLL : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 7, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 7, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR10LRL : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 7, 4, 8]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 7, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,2358079250676146),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR10RL : Box := [(0,2358079250676146),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR10RLL : Box := [(0,2358079250676146),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 3, 1, 11, 6, 7, 8]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,2358079250676146),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 7, 8]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,2358079250676146),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR10RRL : Box := [(0,2358079250676146),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 7, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,2358079250676146),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 7, 8, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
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

theorem source_R10 : hybridView.lookup (15,6842,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR11L : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR11LL : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR11LRL : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,2358079250676146),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (15,6842,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR12L : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR12LL : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR12LLL : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 7, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 7, 0]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (15,6842,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 7, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(2358079250676146,4716158501352293),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR13RL : Box := [(2358079250676146,4716158501352293),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR13RLL : Box := [(2358079250676146,4716158501352293),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 7, 8]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(2358079250676146,4716158501352293),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 7, 8]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(2358079250676146,4716158501352293),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR13RRL : Box := [(2358079250676146,4716158501352293),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 7, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(2358079250676146,4716158501352293),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 7, 8, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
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

theorem source_R13 : hybridView.lookup (15,6843,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR14L : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR14LL : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR14LRL : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 7]⟩,.terminal⟩] .done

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

def boxR14R : Box := [(0,2358079250676146),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (15,6901,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR15L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (15,7120,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0015B023
