import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B161
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63078619955586927,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR00L : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR00LL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR00LLL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR00LLL : native3View.lookup (513,8642,6,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,6,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR00LLR : native3View.lookup (513,8642,7,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,7,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR00LRL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR00LRL : native3View.lookup (513,8642,8,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,8,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR00LRR : native3View.lookup (513,8642,9,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,9,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR00RL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR00RLL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR00RLL : native3View.lookup (513,8642,10,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,10,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR00RLR : native3View.lookup (513,8642,11,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,11,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (513,8642,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63078619955586927,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (513,8642,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63078619955586927,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02L : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02LL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02LLL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR02LLL : native3View.lookup (513,8642,12,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,12,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02LRL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR02LRL : native3View.lookup (513,8642,13,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,13,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,8642,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63078619955586927,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03LLL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

theorem exactR03LLL : native3View.lookup (513,8642,14,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,14,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR03LLR : native3View.lookup (513,8642,15,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,15,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03RL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,8642,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63078619955586927,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04L : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04LL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04LLL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR04LLL : native3View.lookup (513,8642,16,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,16,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04LRL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR04LRL : native3View.lookup (513,8642,17,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,17,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

theorem exactR04LRR : native3View.lookup (513,8642,18,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,18,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04RL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04RLL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR04RLL : native3View.lookup (513,8642,19,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,19,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04RRL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done)

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,8642,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR05LRL : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR05LRL : native3View.lookup (513,8643,3,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8643,3,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR05RL : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR05RLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR05RLL : native3View.lookup (513,8643,4,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8643,4,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR05RRL : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR05RRL : native3View.lookup (513,8643,5,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8643,5,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR05RRR : native3View.lookup (513,8643,6,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8643,6,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,8643,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06LRL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06RL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06RLL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR06RLL : native3View.lookup (513,8644,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06RRL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR06RRR : native3View.lookup (513,8644,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (513,8644,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07L : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07LLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR07LLL : native3View.lookup (513,8644,2,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,2,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR07LLR : native3View.lookup (513,8644,3,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,3,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07LRL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR07LRL : native3View.lookup (513,8644,4,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,4,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR07LRR : native3View.lookup (513,8644,5,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,5,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07RL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07RLL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR07RLL : native3View.lookup (513,8644,6,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,6,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR07RLR : native3View.lookup (513,8644,7,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,7,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07RRL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR07RRL : native3View.lookup (513,8644,8,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,8,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR07RRR : native3View.lookup (513,8644,9,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,9,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,8644,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

theorem exactR08LLL : native3View.lookup (513,8644,10,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,10,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)))

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 3 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR08RL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR08RLL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

theorem exactR08RLL : native3View.lookup (513,8644,11,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,11,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

theorem exactR08RLR : native3View.lookup (513,8644,12,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,12,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (513,8644,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09L : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR09LLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR09LLL : native3View.lookup (513,8644,13,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,13,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR09LLR : native3View.lookup (513,8644,14,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,14,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def boxR09LRL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

theorem exactR09LRL : native3View.lookup (513,8644,15,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,15,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done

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

def boxR09R : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09RL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR09RLL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR09RLL : native3View.lookup (513,8644,16,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,16,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR09RLR : native3View.lookup (513,8644,17,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,17,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,8644,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10L : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10LLL : native3View.lookup (513,8644,18,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,18,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10LLR : native3View.lookup (513,8644,19,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,19,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LRL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10LRL : native3View.lookup (513,8644,20,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,20,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10LRR : native3View.lookup (513,8644,21,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,21,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10RL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10RLL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10RLL : native3View.lookup (513,8644,22,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,22,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10RLR : native3View.lookup (513,8644,23,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,23,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10RRL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (2,0) .done (.branch (1,3) (.branch (0,3) .done (.branch (1,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)) .done))

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10RRR : native3View.lookup (513,8644,24,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,24,0),boxR10RRR,exactR10RRR,hit⟩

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

theorem source_R10 : hybridView.lookup (513,8644,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,8644,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR12L : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR12LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR12LLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR12LLL : native3View.lookup (513,8644,25,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,25,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR12LRL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR12LRL : native3View.lookup (513,8644,26,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8644,26,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,8644,6,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR13LLR : native3View.lookup (513,8645,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8645,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) .done (.branch (1,0) .done .done))

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,8645,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR14L : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR14LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR14LLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR14LLL : native3View.lookup (513,8645,1,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8645,1,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR14LLR : native3View.lookup (513,8645,2,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8645,2,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR14LRL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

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

def boxR14R : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR14RL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR14RLL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR14RLR : native3View.lookup (513,8645,3,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8645,3,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,8645,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15L : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR15LLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR15LLL : native3View.lookup (513,8645,4,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8645,4,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15RL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR15RLL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR15RLL : native3View.lookup (513,8645,5,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8645,5,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,8645,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B161
