import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0671B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(169781706048682566,226375608064910089),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-27196967933712784,-24477271140341506),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]

def boxR00L : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(169781706048682566,198078657056796327),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-27196967933712784,-24477271140341506),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 12, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(198078657056796327,226375608064910089),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-27196967933712784,-24477271140341506),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]

def boxR00RL : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(198078657056796327,226375608064910089),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-27196967933712784,-24477271140341506),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 9, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-27196967933712784,-24477271140341506),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 9, 4, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,0) (.branch (0,0) .done (.branch (2,1) .done (.branch (1,1) .done .done))) .done) .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (671,7,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(169781706048682566,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-27196967933712784,-24477271140341506),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]

def boxR01L : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(169781706048682566,198078657056796327),(-21757574346970227,0),(0,17221764975064777),(-27196967933712784,-24477271140341506),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(198078657056796327,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-27196967933712784,-24477271140341506),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]

def boxR01RL : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-27196967933712784,-24477271140341506),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]

def boxR01RLL : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-27196967933712784,-24477271140341506),(0,4305441243766194),(0,10878787173485113),(0,17221764975064777)]

theorem exactR01RLL : native3View.lookup (671,35,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,35,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-27196967933712784,-24477271140341506),(0,4305441243766194),(10878787173485113,21757574346970226),(0,17221764975064777)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 12, 9, 4]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(198078657056796327,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-27196967933712784,-24477271140341506),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]

def boxR01RRL : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(198078657056796327,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-27196967933712784,-24477271140341506),(0,4305441243766194),(0,10878787173485113),(0,17221764975064777)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(198078657056796327,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-27196967933712784,-24477271140341506),(0,4305441243766194),(10878787173485113,21757574346970226),(0,17221764975064777)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 12, 9, 4]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (671,35,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR02L : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(169781706048682566,183930181552739446),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR02RL : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR02RRL : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done))

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 1, 5, 10, 11]⟩,(.cut 3 8 true (.side 9 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (671,88,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR03L : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(169781706048682566,183930181552739446),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR03RL : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR03RLL : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 10, 11, 6]⟩,(.cut 2 5 true (.side 9 true) .terminal (.cut 1 5 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)))

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR03RLR : native3View.lookup (671,97,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,97,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR03RRL : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR03RRL : native3View.lookup (671,97,1,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,97,1,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR03RRR : native3View.lookup (671,97,2,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,97,2,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (671,97,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR04L : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(169781706048682566,183930181552739446),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR04RL : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) .done .done)))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR04RRL : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 5, 11]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(183930181552739446,198078657056796327),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (671,97,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR05L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR05LL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR05LLL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def boxR05RL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 9, 1, 10, 4]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 1, 4]⟩,.terminal⟩] .done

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

theorem source_R05 : hybridView.lookup (671,310,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR06L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR06LL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR06LLL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done (.branch (0,0) .done .done))

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def boxR06RL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 9, 1, 10, 4]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (671,310,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR07L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR07LL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR07LLL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR07LLR : native3View.lookup (671,316,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,316,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR07LRL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 12, 9, 1, 4]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR07LRR : native3View.lookup (671,316,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,316,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def boxR07RL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 10, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) .done .done)))

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 10, 4]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (671,316,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR08L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR08LL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR08LLL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR08LLR : native3View.lookup (671,316,2,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,316,2,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR08LRL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR08LRR : native3View.lookup (671,316,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,316,3,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def boxR08RL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 10, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) .done .done)))

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 10, 4]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (671,316,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR09L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR09LL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 5]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]

def boxR09LRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR09LRL : native3View.lookup (671,322,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,322,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR09LRR : native3View.lookup (671,322,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,322,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 0 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR09RL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 12, 9, 1, 4]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]

def boxR09RRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR09RRL : native3View.lookup (671,322,2,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,322,2,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR09RRR : native3View.lookup (671,322,3,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,322,3,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 0 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (671,322,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def boxR10L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 10, 5, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) (.branch (2,0) (.branch (2,1) .done (.branch (0,1) .done .done)) .done) .done)))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 10, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (671,322,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR11L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR11LL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]

def boxR11LRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR11LRL : native3View.lookup (671,322,4,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,322,4,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 10, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (0,0) .done .done))

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 0 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(0,5439393586742556),(8610882487532388,17221764975064777)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 1, 5, 4]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,0) .done .done))

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (671,322,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def boxR12L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 10, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) .done .done)))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 10, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (671,322,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR13L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR13LL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

def boxR13LRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR13LRL : native3View.lookup (671,328,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,328,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 5, 4, 6]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 0 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR13RL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 12, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

def boxR13RRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR13RRL : native3View.lookup (671,328,1,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,328,1,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR13RRR : native3View.lookup (671,328,2,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,328,2,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 0 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (671,328,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def boxR14L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 10, 5, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) (.branch (2,0) (.branch (2,1) .done .done) .done) .done)))

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 10, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (671,328,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR15L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR15LL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

def boxR15LRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR15LRL : native3View.lookup (671,328,3,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,328,3,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 0 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (671,328,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0671B000
