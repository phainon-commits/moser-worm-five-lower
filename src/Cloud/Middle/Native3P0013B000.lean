import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0013B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 10, 1, 4, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 10, 1, 7, 4, 8]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (13,114,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 10, 1, 4, 0]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def boxR01RL : Box := [(9432317002704587,14148475504056880),(99039328528398163,106113566280426603),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def boxR01RLL : Box := [(9432317002704587,14148475504056880),(99039328528398163,106113566280426603),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

theorem exactR01RLL : native3View.lookup (13,114,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,114,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(9432317002704587,14148475504056880),(99039328528398163,106113566280426603),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

theorem exactR01RLR : native3View.lookup (13,114,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,114,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(9432317002704587,14148475504056880),(106113566280426603,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def boxR01RRL : Box := [(9432317002704587,14148475504056880),(106113566280426603,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

theorem exactR01RRL : native3View.lookup (13,114,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,114,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(9432317002704587,14148475504056880),(106113566280426603,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

theorem exactR01RRR : native3View.lookup (13,114,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,114,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (13,114,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,-4305441243766195)]

def boxR02L : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR02LL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR02LRL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195)]

theorem exactR02LRL : native3View.lookup (13,260,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,260,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-32636361520455340,-21757574346970227),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(-8610882487532389,-4305441243766195)]

def boxR02RL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-10878787173485114,0),(-8610882487532389,-4305441243766195)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(-8610882487532389,-4305441243766195)]

def boxR02RRL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,-4305441243766195)]

theorem exactR02RRL : native3View.lookup (13,260,1,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,260,1,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-32636361520455340,-21757574346970227),(8610882487532388,17221764975064777),(-10878787173485114,0),(-8610882487532389,-4305441243766195)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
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

theorem source_R02 : hybridView.lookup (13,260,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,-4305441243766195)]

def boxR03L : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,-4305441243766195)]

def boxR03LL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR03LLL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195)]

theorem exactR03LLL : native3View.lookup (13,260,2,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,260,2,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(-8610882487532389,-4305441243766195)]

def boxR03LRL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,-4305441243766195)]

theorem exactR03LRL : native3View.lookup (13,260,3,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,260,3,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(-8610882487532389,-4305441243766195)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 0]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,-4305441243766195)]

def boxR03RL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR03RLL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195)]

theorem exactR03RLL : native3View.lookup (13,260,4,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,260,4,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 7, 12]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(-8610882487532389,-4305441243766195)]

def boxR03RRL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,-4305441243766195)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-8610882487532389,-4305441243766195)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 0]⟩,.terminal⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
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

theorem source_R03 : hybridView.lookup (13,260,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,0),(-1076360310941549,0)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR04LL : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR04LLL : Box := [(4716158501352293,9432317002704587),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(4716158501352293,9432317002704587),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(-1076360310941549,0)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(-1076360310941549,0)]

def boxR04RLL : Box := [(4716158501352293,9432317002704587),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(4716158501352293,9432317002704587),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (0,1) .done .done) .done) .done)

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (13,400,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 4, 7, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 4 8 true (.side 6 true) .terminal (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (13,424,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 2, 5, 10, 1, 4, 7, 0]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(9432317002704587,14148475504056880),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

theorem exactR06LRL : native3View.lookup (13,424,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,424,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(9432317002704587,14148475504056880),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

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

theorem source_R06 : hybridView.lookup (13,424,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(9432317002704587,14148475504056880),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (13,424,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,424,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(9432317002704587,14148475504056880),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (13,424,2,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,424,2,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (13,424,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(9432317002704587,14148475504056880),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (13,424,3,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,424,3,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 9, 2, 10, 1, 6, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(9432317002704587,14148475504056880),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (13,424,4,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,424,4,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (13,424,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(9432317002704587,14148475504056880),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (13,426,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,426,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(9432317002704587,14148475504056880),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (13,426,1,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,426,1,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (13,426,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨36028797018963712,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨36028797018964224,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨36028797018963712,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨36028797018964224,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (13,427,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (13,427,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,427,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 4, 8, 0]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨36028797018963712,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨36028797018964224,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (13,427,1,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,427,1,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (13,427,2,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,427,2,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨36028797018963712,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨36028797018964224,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (13,427,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR12L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 4, 7, 8]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (13,452,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR13L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 12]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR13RL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (13,452,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR14L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR14LL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR14LRL : Box := [(0,4716158501352293),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done)))

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

theorem exactR14LRR : native3View.lookup (13,452,0,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,452,0,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) (.branch (1,1) .done (.branch (0,0) .done .done)) .done))

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (13,452,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR15L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR15LL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR15LLL : Box := [(0,4716158501352293),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

theorem exactR15LLL : native3View.lookup (13,452,1,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,452,1,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,4716158501352293),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (1,3) (.branch (0,0) (.branch (2,3) .done .done) .done) .done))) .done)

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 6, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR15RL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR15RLL : Box := [(0,4716158501352293),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 3, 10, 1, 6, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(0,4716158501352293),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 6, 7, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 6, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (13,452,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0013B000
