import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B051
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR00RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00RLL : native3View.lookup (593,1484,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1484,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR00RLR : native3View.lookup (593,1484,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1484,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR00RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩] (.branch (2,3) (.branch (2,0) .done .done) .done)

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (593,1484,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,0)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (0,0) .done (.branch (2,3) .done (.branch (1,0) .done .done)))

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR01RRR : native3View.lookup (593,1485,0,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1485,0,0),boxR01RRR,exactR01RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (593,1485,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 8, 5, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (593,1485,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,0)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RLL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03RLL : native3View.lookup (593,1485,1,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1485,1,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03RLR : native3View.lookup (593,1485,2,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1485,2,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(10611356628042660,14148475504056880),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (593,1485,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,0)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨26909788832439296,[6, 2, 7, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20986856911281920,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9129312380608000,[3, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9044766979684864,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5986868933913856,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (593,1486,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,0)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨26909788832439296,[6, 2, 7, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20986856911281920,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9129312380608000,[3, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9044766979684864,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5986868933913856,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨26909788832439296,[6, 2, 7, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20986856911281920,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9129312380608000,[3, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9044766979684864,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5986868933913856,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(10611356628042660,14148475504056880),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (593,1486,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,3537118876014220),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR06LLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR06LLL : native3View.lookup (593,1488,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1488,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR06LLR : native3View.lookup (593,1488,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1488,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨33938759092402944,[3, 5, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9963158327920896,[0, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨6845269688624896,[2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21310406928979200,[7, 1, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR06RLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR06RLR : native3View.lookup (593,1488,2,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1488,2,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨33938759092402944,[3, 5, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9963158327920896,[0, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨6845269688624896,[2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21310406928979200,[7, 1, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,1488,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR07LLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR07LLL : native3View.lookup (593,1488,3,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1488,3,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR07LLR : native3View.lookup (593,1488,4,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1488,4,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨33938759092402944,[3, 5, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9963158327920896,[0, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨6845269688624896,[2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21310406928979200,[7, 1, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR07RLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR07RLL : native3View.lookup (593,1488,5,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1488,5,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR07RLR : native3View.lookup (593,1488,6,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1488,6,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨33938759092402944,[3, 5, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9963158327920896,[0, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨6845269688624896,[2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21310406928979200,[7, 1, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (593,1488,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR08LL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (593,1490,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR09LL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR09LLL : native3View.lookup (593,1490,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1490,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR09LLR : native3View.lookup (593,1490,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1490,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR09LRL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR09LRL : native3View.lookup (593,1490,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1490,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR09LRR : native3View.lookup (593,1490,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1490,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR09RRL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (593,1490,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR10LL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR10LRL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,1768559438007110),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(1768559438007110,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR10LRR : native3View.lookup (593,1491,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1491,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (593,1491,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR11LL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11LLL : native3View.lookup (593,1491,1,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1491,1,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11LLR : native3View.lookup (593,1491,2,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1491,2,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR11LRL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR11LRL : native3View.lookup (593,1491,3,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1491,3,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR11LRR : native3View.lookup (593,1491,4,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1491,4,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR11RRL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (593,1491,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LLL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR12LLL : native3View.lookup (593,1493,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1493,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LRL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR12LRL : native3View.lookup (593,1493,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1493,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RLL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR12RLL : native3View.lookup (593,1493,2,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1493,2,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 7 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RRL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR12RRL : native3View.lookup (593,1493,3,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1493,3,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR12RRR : native3View.lookup (593,1493,4,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1493,4,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,1493,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LLL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR13LLL : native3View.lookup (593,1493,5,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1493,5,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR13LLR : native3View.lookup (593,1493,6,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1493,6,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LRL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR13LRL : native3View.lookup (593,1493,7,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1493,7,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (593,1493,8,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1493,8,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(10611356628042660,14148475504056880),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,1493,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RLL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14RLR : native3View.lookup (593,1495,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1495,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨33573657540224000,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨430129281192704,[4, 0, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10057801677078272,[5, 0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27996005539432960,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (593,1495,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,0)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨33573657540224000,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨430129281192704,[4, 0, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10057801677078272,[5, 0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27996005539432960,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(10611356628042660,14148475504056880),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (593,1495,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B051
