import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0143B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(0,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,8610882487532388)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(0,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(0,7074237752028440),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 12, 1, 4, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(9432317002704587,14148475504056880),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR00LRL : Box := [(9432317002704587,14148475504056880),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 6, 12, 1, 4, 8, 11]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(9432317002704587,14148475504056880),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

theorem exactR00LRR : native3View.lookup (143,34,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,34,0,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,14148475504056880),(0,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨60327613307308800,[2, 1, 4, 11]⟩,.terminal⟩,⟨⟨11729980730619136,[2, 12, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (143,34,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(0,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,8610882487532388)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(0,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR01LL : Box := [(9432317002704587,14148475504056880),(0,7074237752028440),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR01LLL : Box := [(9432317002704587,14148475504056880),(0,7074237752028440),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

theorem exactR01LLL : native3View.lookup (143,34,1,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,34,1,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(9432317002704587,14148475504056880),(0,7074237752028440),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

theorem exactR01LLR : native3View.lookup (143,34,2,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,34,2,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,14148475504056880),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 7, 4, 8, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (2,3) .done .done))) .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,14148475504056880),(0,14148475504056880),(222838489188895868,226375608064910089),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨60327613307308800,[2, 1, 4, 11]⟩,.terminal⟩,⟨⟨11729980730619136,[2, 12, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (143,34,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02L : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02LL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 9, 1, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02LRL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR02LRL : native3View.lookup (143,67,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,67,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 1, 4]⟩,.terminal⟩] (.branch (1,0) .done (.branch (1,1) .done .done))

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

def boxR02R : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02RL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 9, 1, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02RRL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR02RRL : native3View.lookup (143,67,1,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,67,1,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 9, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (143,67,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(169781706048682566,198078657056796327),(-21757574346970227,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03L : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03LL : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 1, 7]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03LRL : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 9, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (2,1) .done .done) .done)))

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
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03RL : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 9, 1, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03RRL : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR03RRL : native3View.lookup (143,67,2,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,67,2,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (143,67,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR04L : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR04RL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR04RLL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR04RLL : native3View.lookup (143,67,3,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,67,3,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 4 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 1, 7, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (143,67,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR05L : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR05LL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 9, 1, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR05LRL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR05LRL : native3View.lookup (143,208,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,208,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 1, 4]⟩,.terminal⟩] (.branch (1,0) .done (.branch (1,1) .done .done))

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 4 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR05RL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 9, 1, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR05RRL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR05RRL : native3View.lookup (143,208,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,208,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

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

theorem source_R05 : hybridView.lookup (143,208,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR06L : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR06LL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR06LLL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 4, 10, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR06LRL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 1, 7, 4, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR06RL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR06RLL : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR06RLL : native3View.lookup (143,208,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,208,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 4 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,18864634005409174),(0,28296951008113761),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 1, 7, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (143,208,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done))) .done))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 12, 1, 4, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(4716158501352293,9432317002704587),(0,7074237752028440),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (143,242,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,242,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(4716158501352293,9432317002704587),(7074237752028440,14148475504056880),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 7, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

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

theorem source_R07 : hybridView.lookup (143,242,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR08LL : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (143,355,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR09L : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 9, 4, 8]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 4, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (143,355,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(0,14148475504056880),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(8610882487532388,10763603109415485)]

def boxR10L : Box := [(0,4716158501352293),(0,14148475504056880),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(8610882487532388,10763603109415485)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 11, 0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,4716158501352293),(0,14148475504056880),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(8610882487532388,10763603109415485)]

def boxR10RL : Box := [(0,4716158501352293),(0,7074237752028440),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(8610882487532388,10763603109415485)]

def boxR10RLL : Box := [(0,4716158501352293),(0,7074237752028440),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-1359848396685640,0),(8610882487532388,10763603109415485)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 4, 8, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,1) (.branch (0,3) .done (.branch (2,3) (.branch (1,1) (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done) .done)) .done))

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,4716158501352293),(0,7074237752028440),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(8610882487532388,10763603109415485)]

theorem exactR10RLR : native3View.lookup (143,497,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,497,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,4716158501352293),(7074237752028440,14148475504056880),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(8610882487532388,10763603109415485)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 9, 7, 4, 8, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (143,497,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨43181378099724544,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨16884060176633600,[1, 9, 4, 11, 0, 2]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11232476114546432,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨759679647023360,[9, 4, 11, 0, 2, 12]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR11RL : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR11RRL : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨43181378099724544,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨16884060176633600,[1, 9, 4, 11, 0, 2]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11232476114546432,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨759679647023360,[9, 4, 11, 0, 2, 12]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

theorem exactR11RRR : native3View.lookup (143,518,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,518,0,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (143,518,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,18864634005409174),(28296951008113761,56593902016227522),(212227132560853208,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR12L : Box := [(9432317002704587,18864634005409174),(28296951008113761,56593902016227522),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨43181378099724544,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨16884060176633600,[1, 9, 4, 11, 0, 2]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11232476114546432,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨759679647023360,[9, 4, 11, 0, 2, 12]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,18864634005409174),(28296951008113761,56593902016227522),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (143,518,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR13L : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨43181378099724544,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨16884060176633600,[1, 9, 4, 11, 0, 2]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11232476114546432,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨759679647023360,[9, 4, 11, 0, 2, 12]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR13RL : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR13RLL : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨43181378099724544,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨16884060176633600,[1, 9, 4, 11, 0, 2]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11232476114546432,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨759679647023360,[9, 4, 11, 0, 2, 12]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

theorem exactR13RLR : native3View.lookup (143,518,1,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,518,1,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR13RRL : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨43181378099724544,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨16884060176633600,[1, 9, 4, 11, 0, 2]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11232476114546432,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨759679647023360,[9, 4, 11, 0, 2, 12]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

theorem exactR13RRR : native3View.lookup (143,518,2,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,518,2,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 4 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (143,518,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,18864634005409174),(28296951008113761,56593902016227522),(212227132560853208,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR14L : Box := [(9432317002704587,18864634005409174),(28296951008113761,56593902016227522),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨43181378099724544,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨16884060176633600,[1, 9, 4, 11, 0, 2]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11232476114546432,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨759679647023360,[9, 4, 11, 0, 2, 12]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,18864634005409174),(28296951008113761,56593902016227522),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR14RL : Box := [(9432317002704587,18864634005409174),(28296951008113761,56593902016227522),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR14RLL : Box := [(9432317002704587,18864634005409174),(28296951008113761,56593902016227522),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨43181378099724544,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨16884060176633600,[1, 9, 4, 11, 0, 2]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11232476114546432,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨759679647023360,[9, 4, 11, 0, 2, 12]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(9432317002704587,18864634005409174),(28296951008113761,56593902016227522),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

theorem exactR14RLR : native3View.lookup (143,518,3,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,518,3,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(9432317002704587,18864634005409174),(28296951008113761,56593902016227522),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (143,518,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(0,28296951008113761),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-2719696793371279,0),(12916323731298582,15069044353181679)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-2719696793371279,0),(12916323731298582,15069044353181679)]

def boxR15LL : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-32636361520455340,-27196967933712784),(0,8610882487532388),(-2719696793371279,0),(12916323731298582,15069044353181679)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 1, 10, 8]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-2719696793371279,0),(12916323731298582,15069044353181679)]

def boxR15LRL : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-2719696793371279,0),(12916323731298582,15069044353181679)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 6, 1, 10, 11, 8]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-2719696793371279,0),(12916323731298582,15069044353181679)]

theorem exactR15LRR : native3View.lookup (143,521,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,521,0,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,9432317002704587),(14148475504056880,28296951008113761),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-2719696793371279,0),(12916323731298582,15069044353181679)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (143,521,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0143B000
