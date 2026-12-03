import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0286B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR00L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR00LL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR00LLL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (286,66,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,66,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR00LLR : native3View.lookup (286,66,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,66,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 10, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨52619154384581376,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (286,66,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-14958332363542032),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR01L : Box := [(9432317002704587,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-14958332363542032),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-14958332363542032),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (286,102,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,28296951008113761),(-21757574346970227,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,17221764975064777)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,28296951008113761),(-21757574346970227,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR02LL : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-21757574346970227,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR02LLL : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

theorem exactR02LLL : native3View.lookup (286,331,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,331,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

theorem exactR02LLR : native3View.lookup (286,331,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,331,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,28296951008113761),(-21757574346970227,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (286,331,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,28296951008113761),(-10878787173485114,0),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,17221764975064777)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,28296951008113761),(-10878787173485114,0),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR03LL : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,0),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR03LLL : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

theorem exactR03LLL : native3View.lookup (286,331,2,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,331,2,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-10878787173485114,0),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,28296951008113761),(-10878787173485114,0),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (286,331,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(0,14148475504056880),(-12238635570170754,-10878787173485114),(0,2152720621883097),(-10878787173485114,-9518938776799475),(0,2152720621883097),(0,5439393586742556),(0,8610882487532388)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(0,14148475504056880),(-12238635570170754,-10878787173485114),(0,2152720621883097),(-10878787173485114,-9518938776799475),(0,2152720621883097),(0,5439393586742556),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(0,14148475504056880),(-12238635570170754,-10878787173485114),(0,2152720621883097),(-10878787173485114,-9518938776799475),(0,2152720621883097),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (286,358,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(0,28296951008113761),(-2719696793371279,0),(0,2152720621883097),(-10878787173485114,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,28296951008113761),(-2719696793371279,0),(0,2152720621883097),(-10878787173485114,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR05LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,14148475504056880),(-2719696793371279,0),(0,2152720621883097),(-10878787173485114,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR05LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,14148475504056880),(-2719696793371279,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,14148475504056880),(-2719696793371279,0),(0,2152720621883097),(-5439393586742557,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,2152720621883097),(-10878787173485114,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,28296951008113761),(-2719696793371279,0),(0,2152720621883097),(-10878787173485114,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR05RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,14148475504056880),(-2719696793371279,0),(0,2152720621883097),(-10878787173485114,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR05RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,14148475504056880),(-2719696793371279,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

theorem exactR05RLL : native3View.lookup (286,582,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,582,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,14148475504056880),(-2719696793371279,0),(0,2152720621883097),(-5439393586742557,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

theorem exactR05RLR : native3View.lookup (286,582,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,582,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,2152720621883097),(-10878787173485114,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (286,582,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR06L : Box := [(0,4716158501352293),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]

def boxR06LL : Box := [(0,4716158501352293),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,4716158501352293),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 10, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (286,635,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def boxR07LLL : Box := [(4716158501352293,9432317002704587),(134410517288540364,137947636164554584),(0,7074237752028440),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

theorem exactR07LLL : native3View.lookup (286,637,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,637,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

theorem exactR07LLR : native3View.lookup (286,637,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,637,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (286,637,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def boxR08LLL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

theorem exactR08LLL : native3View.lookup (286,676,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,676,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

theorem exactR08LLR : native3View.lookup (286,676,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,676,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 10, 11, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (2,0) (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))) .done) .done) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (286,676,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(0,14148475504056880),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645),(0,5439393586742556),(0,4305441243766194)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(0,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645),(0,5439393586742556),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645),(0,5439393586742556),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (286,710,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,14148475504056880),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,14148475504056880),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]

def boxR10LL : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,14148475504056880),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def boxR10LLL : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

theorem exactR10LLL : native3View.lookup (286,733,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,733,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

theorem exactR10LLR : native3View.lookup (286,733,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,733,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,14148475504056880),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,14148475504056880),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (286,733,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def boxR11L : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(-5439393586742557,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def boxR11LL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(-5439393586742557,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def boxR11RL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def boxR11RRL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

theorem exactR11RRL : native3View.lookup (286,743,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,743,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

theorem exactR11RRR : native3View.lookup (286,743,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,743,1,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (286,743,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,28296951008113761),(-10878787173485114,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR12L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-10878787173485114,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR12LL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR12LLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]

theorem exactR12LLL : native3View.lookup (286,748,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,748,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨14190277931168256,[1, 4, 7, 0, 2, 5]⟩,.terminal⟩,⟨⟨33516352644425984,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨7212652472713472,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨17138310989620224,[0, 8, 5, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done .done)))

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,28296951008113761),(-10878787173485114,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) (.branch (1,1) .done .done) .done) .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (286,748,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def boxR13LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

theorem exactR13LLL : native3View.lookup (286,756,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(286,756,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨31032160375202560,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12455059476854016,[3, 1, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11410978263637248,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨17159395922234112,[0, 2, 3, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (286,756,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]

def boxR14L : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (286,769,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (286,769,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0286B000
