import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B063
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,1349,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR01LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨32993586148504832,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27002652376657664,[0, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12061355512765440,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (1,3) .done (.branch (2,3) (.branch (1,1) .done .done) .done)))

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,1351,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR02LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨32993586148504832,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27002652376657664,[0, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12061355512765440,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (1,3) .done (.branch (2,3) (.branch (1,1) .done .done) .done)))

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) .done .done)))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,1351,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR03LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨32993586148504832,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27002652376657664,[0, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12061355512765440,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def boxR03LRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨32993586148504832,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27002652376657664,[0, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12061355512765440,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR03LRR : native3View.lookup (113,1351,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1351,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨32993586148504832,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27002652376657664,[0, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12061355512765440,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (1,3) .done .done))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,1351,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR04LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨32993586148504832,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27002652376657664,[0, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12061355512765440,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def boxR04LRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨32993586148504832,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27002652376657664,[0, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12061355512765440,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨32993586148504832,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27002652376657664,[0, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12061355512765440,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (1,3) .done .done))

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,1351,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,0) (.branch (2,0) (.branch (1,0) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done) .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨41688085903872,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨47576579098352384,[3, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24439326853671680,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,1355,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨41688085903872,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨47576579098352384,[3, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24439326853671680,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 7 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,0) .done .done))

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,1355,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨7015624658845184,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨39390072820691968,[1, 3, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨25651896558390784,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR07RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨7015624658845184,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨39390072820691968,[1, 3, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨25651896558390784,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 3, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,1357,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR08LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨7015624658845184,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨39390072820691968,[1, 3, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨25651896558390784,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08LRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨7015624658845184,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨39390072820691968,[1, 3, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨25651896558390784,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨7015624658845184,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨39390072820691968,[1, 3, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨25651896558390784,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨7015624658845184,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨39390072820691968,[1, 3, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨25651896558390784,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR08RRR : native3View.lookup (113,1357,0,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1357,0,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,1357,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,0)]

def boxR09L : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨31721329404315136,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨24207336837085952,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16128927796526848,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨31721329404315136,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨24207336837085952,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16128927796526848,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,1363,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨31721329404315136,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨24207336837085952,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16128927796526848,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨31721329404315136,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨24207336837085952,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16128927796526848,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,1363,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,0)]

def boxR11L : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨31721329404315136,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨24207336837085952,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16128927796526848,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,1) (.branch (1,0) .done (.branch (2,3) .done .done)) .done))

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done (.branch (1,0) .done .done)))

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨31721329404315136,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨24207336837085952,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16128927796526848,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) .done (.branch (2,1) .done .done)))

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,1363,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done (.branch (1,0) .done .done)))

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨31721329404315136,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨24207336837085952,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16128927796526848,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) .done (.branch (2,1) .done .done)))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,1363,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,0)]

def boxR13L : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨31721329404315136,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨24207336837085952,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16128927796526848,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨31721329404315136,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨24207336837085952,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16128927796526848,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,1363,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨31721329404315136,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨24207336837085952,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16128927796526848,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,1363,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,0)]

def boxR15L : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨31721329404315136,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨24207336837085952,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16128927796526848,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,1) (.branch (1,0) .done (.branch (2,3) .done .done)) .done))

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,62489100142917890),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨31721329404315136,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨24207336837085952,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16128927796526848,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) .done (.branch (2,1) .done .done)))

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,1363,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B063
