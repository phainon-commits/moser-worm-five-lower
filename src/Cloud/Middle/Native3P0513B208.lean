import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B208
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-2152720621883098,0)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00LL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨47630233441914880,[5, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6528015760274432,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1508407345002752,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16390937490735872,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done .done))

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(70742377520284405,75458536021636699),(337794852659358022,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 0 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (513,10214,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR01LLL : native3View.lookup (513,10221,4,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10221,4,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR01LLR : native3View.lookup (513,10221,5,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10221,5,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01LRL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-6119317785085377),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR01LRL : native3View.lookup (513,10221,6,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10221,6,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR01LRR : native3View.lookup (513,10221,7,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10221,7,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR01RLL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR01RLL : native3View.lookup (513,10221,8,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10221,8,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR01RLR : native3View.lookup (513,10221,9,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10221,9,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR01RRL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-6119317785085377),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR01RRL : native3View.lookup (513,10221,10,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10221,10,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR01RRR : native3View.lookup (513,10221,11,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10221,11,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (513,10221,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR02LLR : native3View.lookup (513,10221,12,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10221,12,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR02LRL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-6119317785085377),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR02LRL : native3View.lookup (513,10221,13,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10221,13,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR02LRR : native3View.lookup (513,10221,14,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10221,14,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR02RLR : native3View.lookup (513,10221,15,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10221,15,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,10221,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR03LLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,1768559438007110),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03LRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,1768559438007110),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR03LRR : native3View.lookup (513,10222,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10222,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨51104417412334848,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15362804141593344,[2, 1, 3, 5, 4, 0, 6]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5590372483999744,[6, 2, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,10222,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (513,10222,1,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10222,1,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR04LLR : native3View.lookup (513,10222,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10222,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR04LRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR04LRL : native3View.lookup (513,10222,3,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10222,3,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR04LRR : native3View.lookup (513,10222,4,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10222,4,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨51104417412334848,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15362804141593344,[2, 1, 3, 5, 4, 0, 6]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5590372483999744,[6, 2, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,10222,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR05RL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR05RLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 0 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,10225,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-1076360310941549,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR06LRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR06LRR : native3View.lookup (513,10225,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10225,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 0 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def boxR06RRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 0 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (513,10225,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-1076360310941549,0)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07LRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR07LRR : native3View.lookup (513,10225,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10225,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 0 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def boxR07RRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR07RRR : native3View.lookup (513,10225,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10225,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 0 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,10225,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨24172169823518720,[6, 2, 7, 10, 1, 11, 5, 4, 12, 0]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨22396202528277504,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10785623206718720,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8003592421760000,[6, 2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6700006057652992,[12, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) (.branch (2,1) (.branch (1,3) .done (.branch (0,1) .done (.branch (2,3) (.branch (0,0) (.branch (2,0) .done .done) .done) .done))) .done) .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def boxR08LRL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR08LRL : native3View.lookup (513,10227,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10227,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR08LRR : native3View.lookup (513,10227,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10227,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨24172169823518720,[6, 2, 7, 10, 1, 11, 5, 4, 12, 0]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨22396202528277504,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10785623206718720,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8003592421760000,[6, 2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6700006057652992,[12, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) (.branch (2,1) (.branch (1,3) .done (.branch (0,1) .done (.branch (2,0) .done (.branch (2,3) (.branch (0,0) .done .done) .done)))) .done) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (513,10227,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨24172169823518720,[6, 2, 7, 10, 1, 11, 5, 4, 12, 0]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨22396202528277504,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10785623206718720,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8003592421760000,[6, 2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6700006057652992,[12, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09LRL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR09LRL : native3View.lookup (513,10227,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10227,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR09LRR : native3View.lookup (513,10227,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10227,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨24172169823518720,[6, 2, 7, 10, 1, 11, 5, 4, 12, 0]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨22396202528277504,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10785623206718720,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8003592421760000,[6, 2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6700006057652992,[12, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09RRL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨24172169823518720,[6, 2, 7, 10, 1, 11, 5, 4, 12, 0]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨22396202528277504,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10785623206718720,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8003592421760000,[6, 2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6700006057652992,[12, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR09RRR : native3View.lookup (513,10227,4,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10227,4,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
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

theorem source_R09 : hybridView.lookup (513,10227,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR10L : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR10RLL : native3View.lookup (513,10233,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10233,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR10RLR : native3View.lookup (513,10233,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10233,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10RRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10RRL : native3View.lookup (513,10233,4,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10233,4,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,10233,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR11LL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,1768559438007110),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11RL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,10233,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR12LL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR12LLL : native3View.lookup (513,10233,7,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10233,7,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR12LLR : native3View.lookup (513,10233,8,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10233,8,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12LRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR12LRL : native3View.lookup (513,10233,9,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10233,9,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12RL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR12RLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR12RLL : native3View.lookup (513,10233,10,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10233,10,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR12RLR : native3View.lookup (513,10233,11,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10233,11,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def boxR12RRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,10233,6,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13LL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (513,10233,12,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10233,12,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13LRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13RL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR13RLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR13RLL : native3View.lookup (513,10233,13,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10233,13,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def boxR13RRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR13RRL : native3View.lookup (513,10233,14,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10233,14,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,10233,7,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14L : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14RL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR14RRL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(0,1768559438007110),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR14RRR : native3View.lookup (513,10234,0,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10234,0,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,10234,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15RL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15RLL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15RLL : native3View.lookup (513,10234,2,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10234,2,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15RLR : native3View.lookup (513,10234,3,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10234,3,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15RRL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15RRL : native3View.lookup (513,10234,4,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,10234,4,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,10234,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B208
