import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(62489100142917890,63668139768255964),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(62489100142917890,63668139768255964),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-7265432098855454,-6996342021120067),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(62489100142917890,63668139768255964),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-7265432098855454,-6996342021120067),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR00LLL : Box := [(62489100142917890,63668139768255964),(209132153544340764,209574293403842542),(5305678314021330,6189958033024885),(13598483966856391,14278408165199210),(-7265432098855454,-6996342021120067),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(62489100142917890,63668139768255964),(209132153544340764,209574293403842542),(6189958033024885,7074237752028440),(13598483966856391,14278408165199210),(-7265432098855454,-6996342021120067),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(62489100142917890,63668139768255964),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-7265432098855454,-6996342021120067),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨44827097366386944,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨20672360657175808,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨6558136014365184,[0, 2, 8, 1, 6]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (0,3) (.branch (1,0) .done .done) .done)) .done))

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(62489100142917890,63668139768255964),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-7265432098855454,-6996342021120067),(6119317785085375,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨44827097366386944,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨20672360657175808,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨6558136014365184,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,756,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(0,1359848396685639),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01RLL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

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

theorem source_R01 : hybridView.lookup (369,762,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(0,1359848396685639),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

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

theorem source_R02 : hybridView.lookup (369,762,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR03LRL : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨62370166727208192,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨9687427310719744,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,764,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨62370166727208192,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨9687427310719744,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,764,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨17042161182129408,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19623798965928192,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨14828550064257280,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨6454372479096832,[10, 11, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩,⟨⟨14108711346516224,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done) .done))

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR05LLR : native3View.lookup (369,767,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,767,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR05LRL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR05LRR : native3View.lookup (369,767,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,767,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,767,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06LLL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR06LLL : native3View.lookup (369,767,2,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,767,2,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR06LLR : native3View.lookup (369,767,3,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,767,3,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06LRL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR06LRL : native3View.lookup (369,767,4,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,767,4,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨17042161182129408,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19623798965928192,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨14828550064257280,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨6454372479096832,[10, 11, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩,⟨⟨14108711346516224,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done) .done))

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 6, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,767,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨17042161182129408,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19623798965928192,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨14828550064257280,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨6454372479096832,[10, 11, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩,⟨⟨14108711346516224,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done) .done))

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR07LLR : native3View.lookup (369,767,5,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,767,5,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR07LRL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR07LRR : native3View.lookup (369,767,6,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,767,6,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,767,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨23547841244702208,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨21629994143708416,[8, 1, 11, 6, 12, 0, 7, 2]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17859126848075264,[12, 0, 7, 2, 8, 10, 1, 6]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9020631801442048,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR08LLR : native3View.lookup (369,769,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,769,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 3 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨23547841244702208,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨21629994143708416,[8, 1, 11, 6, 12, 0, 7, 2]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17859126848075264,[12, 0, 7, 2, 8, 10, 1, 6]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9020631801442048,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,0) .done (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)))

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 6, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,769,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR09LL : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨23547841244702208,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨21629994143708416,[8, 1, 11, 6, 12, 0, 7, 2]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17859126848075264,[12, 0, 7, 2, 8, 10, 1, 6]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9020631801442048,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09LLR : native3View.lookup (369,769,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,769,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨23547841244702208,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨21629994143708416,[8, 1, 11, 6, 12, 0, 7, 2]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17859126848075264,[12, 0, 7, 2, 8, 10, 1, 6]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9020631801442048,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,769,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8341792409797002,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8341792409797002,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,770,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8341792409797002,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8341792409797002,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11RLL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 12]⟩,.terminal⟩] .done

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

theorem source_R11 : hybridView.lookup (369,770,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8341792409797002,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8341792409797002,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12RLL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8159090380113834),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (369,770,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13RL : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6]⟩,.terminal⟩] .done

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

theorem source_R13 : hybridView.lookup (369,776,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6]⟩,.terminal⟩] .done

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

theorem source_R14 : hybridView.lookup (369,776,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15L : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,778,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B025
