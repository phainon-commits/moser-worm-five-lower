import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0577B012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR00L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR00LL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR00LLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR00LLL : native3View.lookup (577,436,8,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,436,8,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR00LRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR00LRL : native3View.lookup (577,436,9,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,436,9,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR00LRR : native3View.lookup (577,436,10,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,436,10,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR00RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR00RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR00RLL : native3View.lookup (577,436,11,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,436,11,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR00RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR00RRL : native3View.lookup (577,436,12,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,436,12,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (577,436,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,60131020892241743),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR01L : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR01LL : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR01LLL : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR01LLL : native3View.lookup (577,438,1,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,438,1,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨40422392352363776,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨31635201685564160,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR01RL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR01RLL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR01RLL : native3View.lookup (577,438,2,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,438,2,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨40422392352363776,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨31635201685564160,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR01RRL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR01RRL : native3View.lookup (577,438,3,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,438,3,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨40422392352363776,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨31635201685564160,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (577,438,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR02L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR02LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR02LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR02LLL : native3View.lookup (577,438,4,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,438,4,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨40422392352363776,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨31635201685564160,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR02LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR02LRL : native3View.lookup (577,438,5,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,438,5,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨40422392352363776,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨31635201685564160,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR02RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR02RLL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR02RLL : native3View.lookup (577,438,6,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,438,6,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨40422392352363776,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨31635201685564160,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR02RRL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR02RRL : native3View.lookup (577,438,7,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,438,7,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨40422392352363776,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨31635201685564160,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (577,438,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR03L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR03LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR03LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR03LLR : native3View.lookup (577,439,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,439,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR03LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR03LRL : native3View.lookup (577,439,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,439,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR03LRR : native3View.lookup (577,439,2,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,439,2,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (577,439,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR04L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR04LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR04LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨15626430743358976,[12, 0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨3736054728401664,[12, 0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4913645523831552,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨17478803356115968,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨18089368710037504,[12, 0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨12213290976182272,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩] (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR04LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨15626430743358976,[12, 0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨3736054728401664,[12, 0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4913645523831552,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨17478803356115968,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨18089368710037504,[12, 0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨12213290976182272,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩] (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (1,3) .done .done)))) .done)

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR04RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR04RLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR04RLL : native3View.lookup (577,441,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,441,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨15626430743358976,[12, 0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨3736054728401664,[12, 0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4913645523831552,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨17478803356115968,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨18089368710037504,[12, 0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨12213290976182272,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩] (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done)

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR04RRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨15626430743358976,[12, 0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨3736054728401664,[12, 0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4913645523831552,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨17478803356115968,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨18089368710037504,[12, 0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨12213290976182272,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩] (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done)

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (577,441,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR05L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR05LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR05LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR05LLL : native3View.lookup (577,443,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,443,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR05LLR : native3View.lookup (577,443,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,443,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR05LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR05LRR : native3View.lookup (577,443,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,443,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR05RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR05RLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR05RLL : native3View.lookup (577,443,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,443,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR05RLR : native3View.lookup (577,443,4,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,443,4,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR05RRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR05RRR : native3View.lookup (577,443,5,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,443,5,0),boxR05RRR,exactR05RRR,hit⟩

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

theorem source_R05 : hybridView.lookup (577,443,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR06L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR06LL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR06LRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR06LRL : native3View.lookup (577,443,6,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,443,6,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR06RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR06RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR06RLL : native3View.lookup (577,443,7,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,443,7,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR06RLR : native3View.lookup (577,443,8,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,443,8,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR06RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR06RRL : native3View.lookup (577,443,9,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,443,9,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR06RRR : native3View.lookup (577,443,10,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,443,10,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (577,443,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR07L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR07LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR07LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR07LLR : native3View.lookup (577,444,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,444,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR07LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR07LRL : native3View.lookup (577,444,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,444,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR07LRR : native3View.lookup (577,444,2,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,444,2,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR07RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR07RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR07RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR07RRL : native3View.lookup (577,444,3,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,444,3,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR07RRR : native3View.lookup (577,444,4,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,444,4,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (577,444,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,60131020892241743),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR08L : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR08LL : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR08LLL : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR08LLR : native3View.lookup (577,446,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,446,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨20824126648883200,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨38318187947991040,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨12915279441053696,[12, 0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR08RL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR08RLL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR08RLR : native3View.lookup (577,446,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,446,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨20824126648883200,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨38318187947991040,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨12915279441053696,[12, 0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (577,446,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,60131020892241743),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR09L : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR09LL : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR09LLL : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR09LLL : native3View.lookup (577,446,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,446,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨20824126648883200,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨38318187947991040,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨12915279441053696,[12, 0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR09LRL : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨20824126648883200,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨38318187947991040,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨12915279441053696,[12, 0, 2, 10, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR09RL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR09RLL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR09RLL : native3View.lookup (577,446,3,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,446,3,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨20824126648883200,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨38318187947991040,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨12915279441053696,[12, 0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR09RRL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR09RRL : native3View.lookup (577,446,4,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,446,4,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨20824126648883200,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨38318187947991040,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨12915279441053696,[12, 0, 2, 10, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (577,446,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR10L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR10LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR10LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR10LLL : native3View.lookup (577,446,5,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,446,5,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨20824126648883200,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨38318187947991040,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨12915279441053696,[12, 0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR10LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR10LRL : native3View.lookup (577,446,6,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,446,6,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨20824126648883200,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨38318187947991040,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨12915279441053696,[12, 0, 2, 10, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR10RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR10RLL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR10RLL : native3View.lookup (577,446,7,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,446,7,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨20824126648883200,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨38318187947991040,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨12915279441053696,[12, 0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR10RRL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR10RRL : native3View.lookup (577,446,8,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,446,8,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨20824126648883200,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨38318187947991040,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨12915279441053696,[12, 0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (577,446,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR11L : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR11LL : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR11LLL : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR11RL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR11RLL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR11RLL : native3View.lookup (577,447,1,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,447,1,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR11RLR : native3View.lookup (577,447,2,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,447,2,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR11RRL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR11RRL : native3View.lookup (577,447,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,447,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR11RRR : native3View.lookup (577,447,4,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,447,4,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (577,447,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR12L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR12LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR12LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨26855079966382592,[12, 0, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4915092577709568,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5738473720998912,[2, 1, 4, 5, 12, 0]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6080660758028032,[12, 0, 9, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨2304288929617152,[0, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3445201631000832,[4, 12, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨22718796454190848,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,0) .done .done))

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR12LLR : native3View.lookup (577,447,6,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,447,6,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR12LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨26855079966382592,[12, 0, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4915092577709568,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5738473720998912,[2, 1, 4, 5, 12, 0]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6080660758028032,[12, 0, 9, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨2304288929617152,[0, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3445201631000832,[4, 12, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨22718796454190848,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,0) (.branch (0,1) .done (.branch (2,0) .done .done)) .done))

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR12LRR : native3View.lookup (577,447,7,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,447,7,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR12RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR12RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR12RLL : native3View.lookup (577,447,8,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,447,8,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR12RLR : native3View.lookup (577,447,9,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,447,9,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR12RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR12RRL : native3View.lookup (577,447,10,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,447,10,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR12RRR : native3View.lookup (577,447,11,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,447,11,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (577,447,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR13L : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR13LL : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR13LLL : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR13LLL : native3View.lookup (577,448,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,448,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR13LRL : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR13LRL : native3View.lookup (577,448,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,448,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR13RL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR13RLL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR13RLL : native3View.lookup (577,448,2,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,448,2,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR13RLR : native3View.lookup (577,448,3,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,448,3,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR13RRL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR13RRL : native3View.lookup (577,448,4,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,448,4,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR13RRR : native3View.lookup (577,448,5,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,448,5,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (577,448,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR14L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR14LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR14LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR14LLR : native3View.lookup (577,448,6,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,448,6,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR14LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR14LRL : native3View.lookup (577,448,7,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,448,7,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR14LRR : native3View.lookup (577,448,8,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,448,8,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR14RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR14RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR14RLR : native3View.lookup (577,448,9,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,448,9,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR14RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR14RRL : native3View.lookup (577,448,10,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,448,10,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

theorem exactR14RRR : native3View.lookup (577,448,11,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,448,11,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (577,448,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-538180155470775,0)]

def boxR15L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-538180155470775,0)]

def boxR15LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-538180155470775,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-538180155470775,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-538180155470775,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (577,451,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0577B012
