import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0832B044
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00L : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨22566605562153216,[7, 1, 3, 4, 0, 6, 2]⟩,(.rotate 2 .terminal)⟩,⟨⟨14371873541611520,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨14887680768751104,[3, 4, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5586121832066816,[7, 1, 11, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14645312333345280,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,5305678314021330),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (0,3) (.branch (0,1) (.branch (1,0) .done .done) .done) .done))

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(5305678314021330,7074237752028440),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR00RLR : native3View.lookup (832,4400,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4400,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (832,4400,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(0,3537118876014220),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01L : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(0,3537118876014220),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(0,3537118876014220),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(0,3537118876014220),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(0,3537118876014220),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (832,4401,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02L : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR02RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR02RLL : native3View.lookup (832,4401,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4401,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR02RLR : native3View.lookup (832,4401,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4401,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (832,4401,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03RL : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (832,4403,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04RL : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR04RLL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (832,4403,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4403,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 0 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (832,4403,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05RL : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR05RLL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (832,4403,1,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4403,1,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 0 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (832,4403,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (0,0) (.branch (2,1) .done .done) .done)) .done))

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR06RRL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (832,4406,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4406,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (832,4406,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07LRL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR07LRL : native3View.lookup (832,4406,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4406,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07RRL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR07RRL : native3View.lookup (832,4406,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4406,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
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

theorem source_R07 : hybridView.lookup (832,4406,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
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

theorem source_R08 : hybridView.lookup (832,4406,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR09LLL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR09LLL : native3View.lookup (832,4406,3,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4406,3,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09LRL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR09LRL : native3View.lookup (832,4406,4,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4406,4,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR09RLL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR09RLL : native3View.lookup (832,4406,5,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4406,5,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09RRL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR09RRL : native3View.lookup (832,4406,6,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4406,6,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (832,4406,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) .done .done) .done)

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (832,4410,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (832,4410,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 4 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR10RLL : native3View.lookup (832,4410,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (832,4410,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 4 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR10RRL : native3View.lookup (832,4410,4,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,4,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (832,4410,5,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,5,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 4 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (832,4410,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 4 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (0,0) (.branch (2,3) (.branch (1,1) .done .done) .done) .done) .done))

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (832,4410,6,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,6,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (832,4410,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR12LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR12LLL : native3View.lookup (832,4410,7,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,7,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR12LLR : native3View.lookup (832,4410,8,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,8,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR12LRL : native3View.lookup (832,4410,9,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,9,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR12LRR : native3View.lookup (832,4410,10,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,10,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR12RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR12RLL : native3View.lookup (832,4410,11,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,11,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR12RLR : native3View.lookup (832,4410,12,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,12,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR12RRL : native3View.lookup (832,4410,13,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,13,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR12RRR : native3View.lookup (832,4410,14,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,14,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (832,4410,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (832,4410,15,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,15,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13LLR : native3View.lookup (832,4410,16,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,16,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR13LRL : native3View.lookup (832,4410,17,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,17,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR13LRR : native3View.lookup (832,4410,18,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,18,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR13RLL : native3View.lookup (832,4410,19,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,19,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13RLR : native3View.lookup (832,4410,20,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,20,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR13RRL : native3View.lookup (832,4410,21,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,21,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR13RRR : native3View.lookup (832,4410,22,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4410,22,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (832,4410,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨28780775658640640,[12, 0, 9, 6, 2, 7, 1, 8, 4, 5]⟩,(.cut 2 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1550639670200832,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3638307480500224,[2, 1, 4, 5, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11036790174268672,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨10503544677279488,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11044119828824832,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5503416548213248,[6, 2, 7, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,3399620991714097),(-8610882487532389,-7534522176590841),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨28780775658640640,[12, 0, 9, 6, 2, 7, 1, 8, 4, 5]⟩,(.cut 2 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1550639670200832,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3638307480500224,[2, 1, 4, 5, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11036790174268672,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨10503544677279488,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11044119828824832,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5503416548213248,[6, 2, 7, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (832,4411,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨28780775658640640,[12, 0, 9, 6, 2, 7, 1, 8, 4, 5]⟩,(.cut 2 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1550639670200832,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3638307480500224,[2, 1, 4, 5, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11036790174268672,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨10503544677279488,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11044119828824832,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5503416548213248,[6, 2, 7, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

def boxR15LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR15LRL : native3View.lookup (832,4411,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4411,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR15LRR : native3View.lookup (832,4411,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4411,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨28780775658640640,[12, 0, 9, 6, 2, 7, 1, 8, 4, 5]⟩,(.cut 2 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1550639670200832,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3638307480500224,[2, 1, 4, 5, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11036790174268672,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨10503544677279488,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11044119828824832,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5503416548213248,[6, 2, 7, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (832,4411,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0832B044
