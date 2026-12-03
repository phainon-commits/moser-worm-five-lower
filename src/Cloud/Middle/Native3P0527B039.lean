import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B039
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-11558711371827934,-10878787173485114),(13454503886769356,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def boxR00L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-11558711371827934,-10878787173485114),(13454503886769356,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-11558711371827934,-10878787173485114),(13454503886769356,13992684042240130),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR00LLL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-11558711371827934,-10878787173485114),(13454503886769356,13992684042240130),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-11558711371827934,-10878787173485114),(13454503886769356,13992684042240130),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-11558711371827934,-10878787173485114),(13454503886769356,13992684042240130),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-11558711371827934,-10878787173485114),(13454503886769356,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (527,2546,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR01LL : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR01LRL : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 5, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(5381801554707742,6458161865649291)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 5, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR01RL : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR01RLL : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(5381801554707742,6458161865649291)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 1, 11, 4, 5, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR01RRL : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 5, 12, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(5381801554707742,6458161865649291)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 5, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (527,2547,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR02L : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR02LL : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR02LLL : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 5, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-1359848396685640,0),(4305441243766194,6458161865649291)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 5]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR02RL : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR02RLL : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 5, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-1359848396685640,0),(4305441243766194,6458161865649291)]

def boxR02RRL : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-1359848396685640,0),(4305441243766194,5381801554707742)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-1359848396685640,0),(5381801554707742,6458161865649291)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (527,2547,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 4, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LLR : native3View.lookup (527,2554,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (527,2554,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 5]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (527,2554,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (527,2554,2,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,2,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LLR : native3View.lookup (527,2554,3,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,3,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (527,2554,4,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,4,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (527,2554,5,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,5,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (527,2554,6,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,6,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (527,2554,7,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,7,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : hybridView.lookup (527,2554,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (527,2554,8,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,8,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05LLR : native3View.lookup (527,2554,9,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,9,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05LRR : native3View.lookup (527,2554,10,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,10,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (527,2554,11,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,11,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (527,2554,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (527,2554,12,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,12,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LLR : native3View.lookup (527,2554,13,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,13,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (527,2554,14,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,14,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (527,2554,15,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,15,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (527,2554,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07LLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR07LLL : native3View.lookup (527,2554,16,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,16,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 5, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07LRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR07LRL : native3View.lookup (527,2554,17,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,17,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4, 5, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR07RL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR07RLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR07RLL : native3View.lookup (527,2554,18,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,18,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 5]⟩,.terminal⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR07RRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR07RRL : native3View.lookup (527,2554,19,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,19,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4, 5]⟩,.terminal⟩] (.branch (2,3) (.branch (0,1) .done .done) .done)

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (527,2554,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR08LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR08LLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR08LLL : native3View.lookup (527,2554,20,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,20,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 5, 12, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR08LRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR08LRL : native3View.lookup (527,2554,21,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,21,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 5, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR08RLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR08RLL : native3View.lookup (527,2554,22,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,22,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR08RRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR08RRL : native3View.lookup (527,2554,23,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,23,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

theorem exactR08RRR : native3View.lookup (527,2554,24,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2554,24,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (527,2554,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (527,2554,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,7074237752028440),(313919300246262037,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10L : Box := [(4716158501352293,7074237752028440),(313919300246262037,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) .done .done) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,7074237752028440),(313919300246262037,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (527,2569,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11L : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR11LL : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,3537118876014220),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR11LRL : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,3537118876014220),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,3537118876014220),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RLL : native3View.lookup (527,2577,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2577,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,3537118876014220),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 5, 12, 9]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) .done .done))))

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (527,2577,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2577,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (527,2577,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2577,2,0),boxR11RRR,exactR11RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (527,2577,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR12LL : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,3537118876014220),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (527,2577,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13LL : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13LLL : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (527,2577,3,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2577,3,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR13LLR : native3View.lookup (527,2577,4,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2577,4,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13RLL : native3View.lookup (527,2577,5,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2577,5,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13RLR : native3View.lookup (527,2577,6,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2577,6,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (527,2577,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (527,2577,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(7074237752028440,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15L : Box := [(7074237752028440,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨8556259166449920,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨29178087079453440,[0, 2, 7, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18269687585688832,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨16053560206335744,[0, 7, 1, 4, 5]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(7074237752028440,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (527,2588,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0527B039
