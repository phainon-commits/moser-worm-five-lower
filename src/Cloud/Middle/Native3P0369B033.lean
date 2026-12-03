import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B033
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,0)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-7534522176590841),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-7534522176590841),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)) .done)

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-7534522176590841),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00LLR : native3View.lookup (369,949,5,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,949,5,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 0 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(1019886297514229,1359848396685639),(-1076360310941549,0)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-7534522176590841),(1019886297514229,1359848396685639),(-1076360310941549,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-1076360310941549,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,949,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-7534522176590841),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01LRL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR01LRR : native3View.lookup (369,950,0,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,950,0,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 0 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(1019886297514229,1359848396685639),(-1076360310941549,0)]

def boxR01RL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-7534522176590841),(1019886297514229,1359848396685639),(-1076360310941549,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-1076360310941549,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,1) (.branch (0,0) .done .done) .done))

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,950,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-7534522176590841),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02LRL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02LRL : native3View.lookup (369,950,1,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,950,1,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨56854494395736576,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨5048775776015616,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨6252970366805248,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨3460587816480512,[2, 1, 3, 6, 12, 0]⟩,.terminal⟩,⟨⟨440765682889984,[0, 2, 8, 1, 4]⟩,.terminal⟩] (.branch (2,0) .done (.branch (1,3) .done (.branch (2,3) (.branch (1,0) (.branch (0,0) (.branch (0,3) .done .done) .done) .done) .done)))

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 0 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(1019886297514229,1359848396685639),(-1076360310941549,0)]

def boxR02RL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-8610882487532389,-7534522176590841),(1019886297514229,1359848396685639),(-1076360310941549,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-1076360310941549,0)]

def boxR02RRL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-1076360310941549,0)]

theorem exactR02RRL : native3View.lookup (369,950,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,950,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-1076360310941549,0)]

theorem exactR02RRR : native3View.lookup (369,950,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,950,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 0 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,950,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-8610882487532389,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-8610882487532389,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-8610882487532389,-7534522176590841),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-8610882487532389,-6458161865649292),(1019886297514229,1359848396685639),(-1076360310941549,0)]

def boxR03RL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-8610882487532389,-7534522176590841),(1019886297514229,1359848396685639),(-1076360310941549,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done)) .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,951,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR04LL : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR04RL : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR04RLL : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04RLR : native3View.lookup (369,953,0,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,953,0,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,953,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,679924198342819),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,679924198342819),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,679924198342819),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,957,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def boxR06LL : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨50565336081564928,[1, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11584558939115776,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨5722165330361856,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3634633330892032,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨550900355993344,[0, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR06LRL : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨50565336081564928,[1, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11584558939115776,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨5722165330361856,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3634633330892032,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨550900355993344,[0, 2, 1, 6]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR06LRR : native3View.lookup (369,965,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,965,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨50565336081564928,[1, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11584558939115776,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨5722165330361856,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3634633330892032,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨550900355993344,[0, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,965,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,3537118876014220),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,3537118876014220),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,3537118876014220),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 6]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,979,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR08RL : Box := [(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR08RLL : Box := [(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR08RRL : Box := [(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (369,1027,0,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1027,0,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,1027,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR09LL : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR09LLL : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (369,1027,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1027,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR09RLL : Box := [(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (369,1027,2,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1027,2,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 3, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,1) .done .done)

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,1027,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def boxR10LL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def boxR10LLL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (369,1030,2,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1030,2,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def boxR10LRL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 4 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def boxR10RL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def boxR10RLL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

theorem exactR10RLL : native3View.lookup (369,1030,3,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1030,3,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 4 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def boxR10RRL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 4 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,1030,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR11LL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR11LLL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (369,1031,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1031,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 0 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR11RL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,1031,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR12LLL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (369,1031,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1031,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 0 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,1031,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR13LLL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (369,1031,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1031,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) (.branch (0,3) (.branch (1,0) .done (.branch (0,1) .done .done)) .done) .done))

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 0 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR13RLL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (2,1) .done (.branch (2,3) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 0 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,1031,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def boxR14LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def boxR14LRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (369,1045,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1045,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨35179111378751232,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨2659887080809728,[9, 8, 1, 3, 6, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12444975813081856,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4870515583457536,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨9722259776646912,[10, 1, 3, 6, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7180844405180672,[6, 12, 0, 9, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨35179111378751232,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨2659887080809728,[9, 8, 1, 3, 6, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12444975813081856,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4870515583457536,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨9722259776646912,[10, 1, 3, 6, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7180844405180672,[6, 12, 0, 9, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,1045,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(63668139768255964,66026219018932111),(208690013684838987,209574293403842542),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 0 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 12, 0, 9, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (1,1) (.branch (2,3) .done .done) .done))))

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,1047,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B033
