import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0770B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR00LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done))

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR00RL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR00RLL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR00RLL : native3View.lookup (770,1763,5,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1763,5,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR00RLR : native3View.lookup (770,1763,6,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1763,6,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR00RRL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR00RRL : native3View.lookup (770,1763,7,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1763,7,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done))

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (770,1763,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def boxR01LLL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR01LLL : native3View.lookup (770,1763,8,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1763,8,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def boxR01RLL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR01RLL : native3View.lookup (770,1763,9,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1763,9,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩] .done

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

theorem source_R01 : hybridView.lookup (770,1763,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR02RL : Box := [(58951981266903670,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR02RLL : Box := [(58951981266903670,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(-19037877553598949,-17678029156913310),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨26117669590586368,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨45939924447341568,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(58951981266903670,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR02RLR : native3View.lookup (770,1771,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1771,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(58951981266903670,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (770,1771,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (770,1771,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨41648947553539328,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨3107111799805184,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨27301534684583424,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (770,1773,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-20397725950284588,-19717801751941769),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-20397725950284588,-19717801751941769),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-20397725950284588,-19717801751941769),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (770,1778,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19717801751941769,-19037877553598949),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19717801751941769,-19037877553598949),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19717801751941769,-19037877553598949),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR06RL : Box := [(61310060517579817,63668139768255964),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(-19717801751941769,-19037877553598949),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR06RLL : Box := [(61310060517579817,63668139768255964),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(-19717801751941769,-19037877553598949),(-6996342021120067,-6458161865649292),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done .done) .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(61310060517579817,63668139768255964),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(-19717801751941769,-19037877553598949),(-6996342021120067,-6458161865649292),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,63668139768255964),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-19717801751941769,-19037877553598949),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (770,1779,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨47773944941361152,[11, 4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨24283649096566784,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR07RL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR07RLL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

theorem exactR07RLL : native3View.lookup (770,1782,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1782,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (2,1) (.branch (0,0) .done .done) .done))) .done)

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR07RRL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (770,1782,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨47773944941361152,[11, 4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨24283649096566784,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR08RL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR08RLL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

theorem exactR08RLL : native3View.lookup (770,1782,1,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1782,1,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR08RRL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (770,1782,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨47773944941361152,[11, 4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨24283649096566784,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR09RL : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR09RLL : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (770,1782,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR10LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (770,1841,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR11L : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR11LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (770,1841,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR12L : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR12LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR12LRL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR12LRR : native3View.lookup (770,1841,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1841,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (770,1841,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR13L : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (770,1841,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(60131020892241743,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,4421398595017775),(-16318180760227671,-13598483966856393),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,538180155470774)]

def boxR14L : Box := [(60131020892241743,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,4421398595017775),(-16318180760227671,-13598483966856393),(-4843621399236970,-4305441243766195),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,538180155470774)]

def boxR14LL : Box := [(60131020892241743,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,4421398595017775),(-16318180760227671,-14958332363542032),(-4843621399236970,-4305441243766195),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,538180155470774)]

def boxR14LLL : Box := [(60131020892241743,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,4421398595017775),(-16318180760227671,-14958332363542032),(-4843621399236970,-4305441243766195),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(0,538180155470774)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(60131020892241743,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,4421398595017775),(-16318180760227671,-14958332363542032),(-4843621399236970,-4305441243766195),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(0,538180155470774)]

theorem exactR14LLR : native3View.lookup (770,1846,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1846,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(60131020892241743,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,4421398595017775),(-14958332363542032,-13598483966856393),(-4843621399236970,-4305441243766195),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,538180155470774)]

def boxR14LRL : Box := [(60131020892241743,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,4421398595017775),(-14958332363542032,-13598483966856393),(-4843621399236970,-4305441243766195),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(0,538180155470774)]

theorem exactR14LRL : native3View.lookup (770,1846,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1846,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(60131020892241743,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,4421398595017775),(-14958332363542032,-13598483966856393),(-4843621399236970,-4305441243766195),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(0,538180155470774)]

theorem exactR14LRR : native3View.lookup (770,1846,3,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1846,3,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(60131020892241743,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,4421398595017775),(-16318180760227671,-13598483966856393),(-4843621399236970,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,538180155470774)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (770,1846,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR15L : Box := [(56593902016227524,66026219018932111),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨44947977696538368,[0, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨6928980744990720,[8, 5, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨20180635596398848,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,66026219018932111),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (770,1864,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0770B008
