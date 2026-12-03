import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0525B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-6458161865649292,-4305441243766195)]

def boxR00L : Box := [(0,18864634005409174),(311266461089251372,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-6458161865649292,-4305441243766195)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-6458161865649292,-4305441243766195)]

def boxR00RL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR00RLL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR00RLL : native3View.lookup (525,534,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,534,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def boxR00RRL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

theorem exactR00RRL : native3View.lookup (525,534,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,534,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (525,534,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195)]

def boxR01L : Box := [(0,18864634005409174),(311266461089251372,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195)]

def boxR01RL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195)]

def boxR01RLL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 8, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 8, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (525,534,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-6458161865649292,-4305441243766195)]

def boxR02L : Box := [(0,18864634005409174),(311266461089251372,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-6458161865649292,-4305441243766195)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 0]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-6458161865649292,-4305441243766195)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (525,534,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03LL : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 4, 5, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03RL : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (525,569,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,1) .done .done) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (525,569,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,1) .done .done) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def boxR05RL : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def boxR05RRL : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

theorem exactR05RRL : native3View.lookup (525,569,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,569,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (525,569,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (525,684,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,684,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨36874220764454144,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨34144420439881984,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨1038952833591808,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (525,684,1,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,684,1,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨36874220764454144,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨34144420439881984,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨1038952833591808,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (525,684,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 0]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 5, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (525,684,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (525,684,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 0]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (525,684,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,11790396253380733),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(9432317002704587,11790396253380733),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,11790396253380733),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR10RL : Box := [(9432317002704587,11790396253380733),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(9432317002704587,11790396253380733),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR10RRL : Box := [(9432317002704587,11790396253380733),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(9432317002704587,11790396253380733),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (525,691,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4, 0, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,11790396253380733),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 5, 0, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (525,691,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,11790396253380733),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 5]⟩,.terminal⟩] (.branch (1,0) .done (.branch (2,0) .done .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (525,691,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,11790396253380733),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(9432317002704587,11790396253380733),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4, 5, 0, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,11790396253380733),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 5, 0, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (1,3) (.branch (2,3) .done .done) .done) .done) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (525,691,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,11790396253380733),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(9432317002704587,11790396253380733),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-3229080932824647,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,11790396253380733),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(9432317002704587,11790396253380733),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-3229080932824647,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(9432317002704587,11790396253380733),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-3229080932824647,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (525,691,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(11790396253380733,14148475504056880),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR15L : Box := [(11790396253380733,14148475504056880),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(11790396253380733,14148475504056880),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR15RL : Box := [(11790396253380733,14148475504056880),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(11790396253380733,14148475504056880),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR15RRL : Box := [(11790396253380733,14148475504056880),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (525,692,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,692,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(11790396253380733,14148475504056880),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (525,692,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0525B002
