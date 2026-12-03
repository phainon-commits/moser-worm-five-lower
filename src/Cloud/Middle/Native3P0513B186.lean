import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B186
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR00LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR00LRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

theorem exactR00LRL : native3View.lookup (513,9407,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9407,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨23408463123585024,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨12329919067606016,[0, 2, 7, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨14297819074458624,[0, 2, 7, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨22021392772278272,[11, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (513,9407,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR01LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR01LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

theorem exactR01LLL : native3View.lookup (513,9407,1,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9407,1,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨23408463123585024,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨12329919067606016,[0, 2, 7, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨14297819074458624,[0, 2, 7, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨22021392772278272,[11, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR01LRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

theorem exactR01LRL : native3View.lookup (513,9407,2,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9407,2,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨23408463123585024,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨12329919067606016,[0, 2, 7, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨14297819074458624,[0, 2, 7, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨22021392772278272,[11, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (513,9407,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR02L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR02LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR02LLL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR02LLR : native3View.lookup (513,9416,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9416,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,9416,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR03L : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR03LL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR03LLL : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR03LLL : native3View.lookup (513,9416,1,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9416,1,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR03LLR : native3View.lookup (513,9416,2,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9416,2,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,9416,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR04L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR04LL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR04LLL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

theorem exactR04LLL : native3View.lookup (513,9417,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9417,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR04LRL : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

theorem exactR04LRL : native3View.lookup (513,9417,1,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9417,1,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

theorem exactR04LRR : native3View.lookup (513,9417,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9417,2,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,9417,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR05L : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR05LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR05LLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

theorem exactR05LLL : native3View.lookup (513,9417,3,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9417,3,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

theorem exactR05LLR : native3View.lookup (513,9417,4,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9417,4,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR05LRL : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

theorem exactR05LRL : native3View.lookup (513,9417,5,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9417,5,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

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

def boxR05R : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,9417,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR06L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR06LL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR06LLL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR06LLL : native3View.lookup (513,9419,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9419,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR06LRL : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR06LRL : native3View.lookup (513,9419,1,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9419,1,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨16412197846730752,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17231202942969856,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10135267546809856,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨5947433646835200,[5, 0, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9272833468077824,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13058658586504448,[4, 0, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,0) (.branch (1,3) .done .done) .done))) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (513,9419,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR07L : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR07LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR07LLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR07LLL : native3View.lookup (513,9419,2,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9419,2,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨16412197846730752,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17231202942969856,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10135267546809856,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨5947433646835200,[5, 0, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9272833468077824,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13058658586504448,[4, 0, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,0) .done .done))) .done)

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR07LRL : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,9419,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR08LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR08LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR08LLR : native3View.lookup (513,9421,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9421,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (513,9421,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR09LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR09LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR09LLL : native3View.lookup (513,9421,1,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9421,1,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,9421,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR10LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨44624806518696704,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27432787519231232,[7, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR10LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR10LRL : native3View.lookup (513,9422,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9422,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨44624806518696704,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27432787519231232,[7, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨44624806518696704,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27432787519231232,[7, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,9422,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR11LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR11LLL : native3View.lookup (513,9423,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9423,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR11LLR : native3View.lookup (513,9423,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9423,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR11LRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR11LRL : native3View.lookup (513,9423,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9423,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR11LRR : native3View.lookup (513,9423,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9423,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,9423,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR12LRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4079545190056918,-3399620991714099),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR12LRL : native3View.lookup (513,9423,4,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9423,4,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,9423,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR13LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR13LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR13LLL : native3View.lookup (513,9423,5,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9423,5,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR13LLR : native3View.lookup (513,9423,6,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9423,6,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR13LRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR13LRR : native3View.lookup (513,9423,7,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9423,7,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,9423,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR14LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4079545190056918,-3399620991714099),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR14LLL : native3View.lookup (513,9423,8,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9423,8,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,9423,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR15LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR15LLL : native3View.lookup (513,9425,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9425,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR15LLR : native3View.lookup (513,9425,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9425,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR15RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR15RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR15RLL : native3View.lookup (513,9425,2,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9425,2,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,9425,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B186
