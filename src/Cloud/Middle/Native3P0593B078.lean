import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B078
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR00L : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR00LL : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR00LRL : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00LRL : native3View.lookup (593,2341,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2341,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00LRR : native3View.lookup (593,2341,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2341,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (593,2341,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR01L : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR01LL : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LRL : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(14148475504056880,21222713256085320),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01LRL : native3View.lookup (593,2341,2,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2341,2,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(21222713256085320,28296951008113761),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (593,2341,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (593,2345,2,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2345,2,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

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

theorem source_R02 : hybridView.lookup (593,2345,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR03LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done .done) .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (593,2345,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨2778996562638080,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨40975886978904320,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨13441808043395328,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨14860902452990208,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RRL : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨2778996562638080,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨40975886978904320,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨13441808043395328,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨14860902452990208,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (593,2346,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2346,0,0),boxR04RRR,exactR04RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (593,2346,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (593,2346,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR06L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,2346,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR07L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07RRL : native3View.lookup (593,2347,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2347,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (593,2347,1,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2347,1,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (593,2347,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (593,2347,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR09L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,1) (.branch (0,3) .done (.branch (0,1) (.branch (2,0) .done .done) .done)) .done)) .done)

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (593,2347,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR10LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LRL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10LRL : native3View.lookup (593,2352,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2352,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10LRR : native3View.lookup (593,2352,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2352,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10RL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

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

theorem source_R10 : hybridView.lookup (593,2352,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR11LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11LRR : native3View.lookup (593,2352,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2352,2,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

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

theorem source_R11 : hybridView.lookup (593,2352,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR12LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done .done) .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,2352,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR13L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done)))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,2359,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR14L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR14LL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR14LLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR14LLR : native3View.lookup (593,2359,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2359,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR14RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (593,2359,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR15LL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (593,2359,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B078
