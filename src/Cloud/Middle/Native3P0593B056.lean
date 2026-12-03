import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B056
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5381801554707744,-4843621399236970),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5381801554707744,-4843621399236970),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR00LL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5381801554707744,-4843621399236970),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-5381801554707744,-4843621399236970),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (593,1614,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1614,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-5381801554707744,-4843621399236970),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done)) .done))

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5381801554707744,-4843621399236970),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR00LRL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-5381801554707744,-4843621399236970),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR00LRL : native3View.lookup (593,1614,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1614,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-5381801554707744,-4843621399236970),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR00LRR : native3View.lookup (593,1614,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1614,2,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5381801554707744,-4843621399236970),(-679924198342820,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (593,1614,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(0,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR01RLL : native3View.lookup (593,1619,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1619,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR01RRL : native3View.lookup (593,1619,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1619,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR01RRR : native3View.lookup (593,1619,2,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1619,2,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (593,1619,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (593,1621,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1621,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R02 : hybridView.lookup (593,1621,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,0)]

def boxR03LL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03LRL : native3View.lookup (593,1621,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1621,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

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

def boxR03R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (593,1621,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,0)]

def boxR04LL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LRL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (593,1623,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1623,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (593,1623,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1623,1,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04RL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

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

theorem source_R04 : hybridView.lookup (593,1623,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR05LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR05LLR : native3View.lookup (593,1626,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1626,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨1717035765788160,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28420462108701952,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 3 9 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22466707793891072,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2319202777678848,[8, 5, 12, 0, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11097962273246720,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6036223318621184,[3, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR05RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (593,1626,1,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1626,1,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR05RLR : native3View.lookup (593,1626,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1626,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨1717035765788160,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28420462108701952,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 3 9 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22466707793891072,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2319202777678848,[8, 5, 12, 0, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11097962273246720,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6036223318621184,[3, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (2,0) .done .done) .done)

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

theorem source_R05 : hybridView.lookup (593,1626,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR06RLL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR06RLR : native3View.lookup (593,1627,0,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1627,0,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,1627,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR07LLL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR07LLL : native3View.lookup (593,1627,1,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1627,1,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR07LLR : native3View.lookup (593,1627,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1627,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR07RLL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR07RLL : native3View.lookup (593,1627,3,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1627,3,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR07RLR : native3View.lookup (593,1627,4,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1627,4,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR07RRL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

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

theorem source_R07 : hybridView.lookup (593,1627,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR08LL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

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

theorem source_R08 : hybridView.lookup (593,1627,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR09RLL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (593,1628,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1628,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR09RLR : native3View.lookup (593,1628,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1628,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨2722849446157568,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5428475080732416,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29643230625084672,[7, 1, 3, 8, 4, 5, 0, 6, 2]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨27632992965153792,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨101685875918592,[11, 5, 12, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6528360044880896,[3, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (593,1628,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR10LLL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (593,1628,2,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1628,2,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR10LLR : native3View.lookup (593,1628,3,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1628,3,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨2722849446157568,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5428475080732416,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29643230625084672,[7, 1, 3, 8, 4, 5, 0, 6, 2]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨27632992965153792,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨101685875918592,[11, 5, 12, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6528360044880896,[3, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR10RLL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR10RLL : native3View.lookup (593,1628,4,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1628,4,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR10RLR : native3View.lookup (593,1628,5,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1628,5,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨2722849446157568,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5428475080732416,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29643230625084672,[7, 1, 3, 8, 4, 5, 0, 6, 2]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨27632992965153792,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨101685875918592,[11, 5, 12, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6528360044880896,[3, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (593,1628,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done) .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨2722849446157568,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5428475080732416,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29643230625084672,[7, 1, 3, 8, 4, 5, 0, 6, 2]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨27632992965153792,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨101685875918592,[11, 5, 12, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6528360044880896,[3, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR11RLL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11RLL : native3View.lookup (593,1628,6,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1628,6,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] (.branch (2,3) (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done .done) .done)))) .done) .done)

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨2722849446157568,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5428475080732416,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29643230625084672,[7, 1, 3, 8, 4, 5, 0, 6, 2]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨27632992965153792,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨101685875918592,[11, 5, 12, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6528360044880896,[3, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (593,1628,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR12RLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR12RLL : native3View.lookup (593,1632,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1632,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR12RLR : native3View.lookup (593,1632,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1632,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (593,1632,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR13LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (593,1634,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1634,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,0) .done .done))

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR13LRL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR13LRL : native3View.lookup (593,1634,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1634,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,3) .done .done) .done)

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,1634,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR14LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14LLL : native3View.lookup (593,1634,2,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1634,2,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (593,1634,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR15RLL : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR15RLL : native3View.lookup (593,1636,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1636,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15RLR : native3View.lookup (593,1636,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1636,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (593,1636,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B056
