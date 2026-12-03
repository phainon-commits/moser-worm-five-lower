import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0005B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR00L : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 7, 4, 8]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 6, 7, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (5,67,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR01L : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR01LL : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 7, 8]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (5,67,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR02L : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR02LL : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (5,73,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-32636361520455340,-27196967933712784),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR03LL : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 10, 1, 6, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-32636361520455340,-27196967933712784),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 9, 10, 1, 6, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (5,73,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR04LL : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR04LRL : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(14148475504056880,21222713256085320),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(21222713256085320,28296951008113761),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

theorem exactR04LRR : native3View.lookup (5,73,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,73,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (5,73,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-32636361520455340,-27196967933712784),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-32636361520455340,-27196967933712784),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 2, 10, 1, 6, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (5,73,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR06L : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR06LL : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR06LLL : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

theorem exactR06LLR : native3View.lookup (5,73,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,73,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR06LRL : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (0,0) (.branch (2,0) .done .done) .done))))) .done)

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

theorem exactR06LRR : native3View.lookup (5,73,2,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,73,2,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (5,73,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (5,80,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-4305441243766195,-2152720621883098),(-32636361520455340,-27196967933712784),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR08L : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-4305441243766195,-2152720621883098),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 9, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-32636361520455340,-27196967933712784),(-4305441243766195,-2152720621883098),(-32636361520455340,-27196967933712784),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 9, 10, 1, 6, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (5,80,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR09L : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR09LL : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR09LLL : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

theorem exactR09LLR : native3View.lookup (5,80,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,80,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR09LRL : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

theorem exactR09LRR : native3View.lookup (5,80,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,80,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 7, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (5,80,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR10L : Box := [(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR10LL : Box := [(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR10LLL : Box := [(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

theorem exactR10LLL : native3View.lookup (5,98,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,98,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 7, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR10LRL : Box := [(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

theorem exactR10LRL : native3View.lookup (5,98,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,98,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))) .done)

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR10RL : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR10RLL : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

theorem exactR10RLL : native3View.lookup (5,98,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,98,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

theorem exactR10RLR : native3View.lookup (5,98,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,98,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR10RRL : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

theorem exactR10RRL : native3View.lookup (5,98,4,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,98,4,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

theorem exactR10RRR : native3View.lookup (5,98,5,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,98,5,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (5,98,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR11LL : Box := [(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(28296951008113761,42445426512170641),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR11LLL : Box := [(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(28296951008113761,42445426512170641),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

theorem exactR11LLL : native3View.lookup (5,98,6,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,98,6,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(28296951008113761,42445426512170641),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

theorem exactR11LLR : native3View.lookup (5,98,7,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,98,7,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(42445426512170641,56593902016227522),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 3, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR11RL : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(28296951008113761,42445426512170641),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR11RLL : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(28296951008113761,42445426512170641),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

theorem exactR11RLL : native3View.lookup (5,98,8,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,98,8,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(28296951008113761,42445426512170641),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

theorem exactR11RLR : native3View.lookup (5,98,9,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(5,98,9,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(42445426512170641,56593902016227522),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 3, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (5,98,1,0) = some boxR11 := by native_decide
end FifthStrict.CloudMiddle.Native3P0005B000
