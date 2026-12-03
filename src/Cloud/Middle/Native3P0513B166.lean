import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B166
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR00LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR00LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR00LLL : native3View.lookup (513,8705,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8705,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR00LLR : native3View.lookup (513,8705,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8705,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨43349379217564672,[2, 1, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨24139147065504512,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4569067754858752,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (513,8705,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR01LLL : native3View.lookup (513,8705,2,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8705,2,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨43349379217564672,[2, 1, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨24139147065504512,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4569067754858752,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR01LRL : native3View.lookup (513,8705,3,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8705,3,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨43349379217564672,[2, 1, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨24139147065504512,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4569067754858752,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨43349379217564672,[2, 1, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨24139147065504512,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4569067754858752,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (513,8705,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR02LLL : native3View.lookup (513,8705,4,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8705,4,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-679924198342820,0),(-1076360310941549,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR02LRL : native3View.lookup (513,8705,5,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8705,5,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-679924198342820,0),(-1076360310941549,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

def boxR02R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨43349379217564672,[2, 1, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨24139147065504512,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4569067754858752,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,8705,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR03LRR : native3View.lookup (513,8708,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8708,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03RLL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR03RLR : native3View.lookup (513,8708,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8708,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03RRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

theorem exactR03RRL : native3View.lookup (513,8708,2,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8708,2,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (513,8708,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8708,3,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (513,8708,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR04LRL : native3View.lookup (513,8708,4,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8708,4,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-679924198342820,0),(-1076360310941549,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 3, 5]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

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

def boxR04R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04RLL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR04RLL : native3View.lookup (513,8708,5,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8708,5,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-679924198342820,0),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04RRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR04RRL : native3View.lookup (513,8708,6,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8708,6,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-679924198342820,0),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 3, 8, 5]⟩,.terminal⟩] .done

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

theorem source_R04 : hybridView.lookup (513,8708,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR05LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨26046355461428224,[2, 1, 11, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨14424648241894656,[3, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨14181978886530048,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨13832730835873792,[0, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3571880612201216,[1, 3, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR05LRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR05LRR : native3View.lookup (513,8710,0,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8710,0,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨26046355461428224,[2, 1, 11, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨14424648241894656,[3, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨14181978886530048,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨13832730835873792,[0, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3571880612201216,[1, 3, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,8710,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR06LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨26046355461428224,[2, 1, 11, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨14424648241894656,[3, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨14181978886530048,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨13832730835873792,[0, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3571880612201216,[1, 3, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR06LRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR06LRR : native3View.lookup (513,8710,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8710,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨26046355461428224,[2, 1, 11, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨14424648241894656,[3, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨14181978886530048,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨13832730835873792,[0, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3571880612201216,[1, 3, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (513,8710,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR07LLR : native3View.lookup (513,8711,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8711,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨13340570913716736,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨21836090668949248,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨36880932455261952,[2, 1, 3, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

theorem exactR07RLL : native3View.lookup (513,8711,1,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8711,1,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR07RLR : native3View.lookup (513,8711,2,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8711,2,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨13340570913716736,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨21836090668949248,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨36880932455261952,[2, 1, 3, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,8711,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR08RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR08RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR08RLL : native3View.lookup (513,8711,3,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8711,3,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨13340570913716736,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨21836090668949248,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨36880932455261952,[2, 1, 3, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-679924198342820,0),(-1076360310941549,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (513,8711,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨19372926516446720,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨8879828243922176,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨35590087833625600,[5, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8214751443933440,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,8719,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,-1614540466412324)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,-1614540466412324)]

def boxR10LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

def boxR10LLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨47328914177614848,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3384369942333184,[5, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨6350660540079872,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14993649377900032,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1614540466412324)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨47328914177614848,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3384369942333184,[5, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨6350660540079872,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14993649377900032,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,-1614540466412324)]

def boxR10RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

def boxR10RLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

theorem exactR10RLL : native3View.lookup (513,8720,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8720,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨47328914177614848,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3384369942333184,[5, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨6350660540079872,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14993649377900032,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1614540466412324)]

def boxR10RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1614540466412324)]

theorem exactR10RRL : native3View.lookup (513,8720,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8720,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1614540466412324)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨47328914177614848,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3384369942333184,[5, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨6350660540079872,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14993649377900032,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,8720,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,-1614540466412324)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,-1614540466412324)]

def boxR11LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

def boxR11LLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨47328914177614848,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3384369942333184,[5, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨6350660540079872,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14993649377900032,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1614540466412324)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨47328914177614848,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3384369942333184,[5, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨6350660540079872,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14993649377900032,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,-1614540466412324)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,8720,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

def boxR12L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

def boxR12LL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

def boxR12RL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

def boxR12RRL : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

theorem exactR12RRR : native3View.lookup (513,8724,0,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8724,0,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,8724,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1345450388676937,-1076360310941549)]

def boxR13L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1345450388676937,-1076360310941549)]

def boxR13LL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1345450388676937,-1076360310941549)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1345450388676937,-1076360310941549)]

def boxR13LRL : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-1359848396685640,-679924198342820),(-1345450388676937,-1076360310941549)]

theorem exactR13LRL : native3View.lookup (513,8724,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8724,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1345450388676937,-1076360310941549)]

theorem exactR13LRR : native3View.lookup (513,8724,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8724,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1345450388676937,-1076360310941549)]

def boxR13RL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1345450388676937,-1076360310941549)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1345450388676937,-1076360310941549)]

def boxR13RRL : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1345450388676937,-1076360310941549)]

theorem exactR13RRL : native3View.lookup (513,8724,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8724,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1345450388676937,-1076360310941549)]

theorem exactR13RRR : native3View.lookup (513,8724,4,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8724,4,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,8724,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

def boxR14L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨26902187264364032,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨8799916506113024,[5, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9564156012540160,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨20348270645022464,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6443063609888256,[7, 1, 8, 4, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

def boxR14RL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

def boxR14RLL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

theorem exactR14RLR : native3View.lookup (513,8726,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8726,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨26902187264364032,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨8799916506113024,[5, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9564156012540160,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨20348270645022464,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6443063609888256,[7, 1, 8, 4, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,8726,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1614540466412324,-1076360310941549)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨40657137914962688,[8, 5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15770805961936896,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨10691694136260608,[8, 5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4937956024767744,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1614540466412324,-1076360310941549)]

def boxR15RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1614540466412324,-1076360310941549)]

def boxR15RLL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

theorem exactR15RLL : native3View.lookup (513,8728,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8728,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

theorem exactR15RLR : native3View.lookup (513,8728,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8728,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨40657137914962688,[8, 5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15770805961936896,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨10691694136260608,[8, 5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4937956024767744,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,8728,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B166
