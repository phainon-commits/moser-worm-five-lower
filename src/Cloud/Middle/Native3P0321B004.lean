import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0321B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00L : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR00LL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00LRL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6, 4, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00RL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RRL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (321,238,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01L : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01LL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01RL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (321,238,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR02LL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02LRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 2, 1, 3, 4, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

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

def boxR02R : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02RL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 1, 3, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (321,238,0,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,238,0,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (321,238,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR03RL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (321,238,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,238,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (321,238,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR04LL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04LRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 3, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : hybridView.lookup (321,238,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR05LL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05LRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05RL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R05 : hybridView.lookup (321,238,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR06RL : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR06RLL : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1, 4, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR06RRL : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR06RRR : native3View.lookup (321,245,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,245,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (321,245,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR07L : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR07LL : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (2,1) .done .done)))

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07RL : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07RLL : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR07RLR : native3View.lookup (321,245,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,245,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07RRL : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR07RRR : native3View.lookup (321,245,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,245,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (321,245,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR08L : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR08RL : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (321,245,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09RL : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09RRL : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR09RRR : native3View.lookup (321,245,3,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,245,3,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (321,245,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10RL : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10RLL : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR10RLR : native3View.lookup (321,245,4,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,245,4,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (321,245,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,14148475504056880),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11LL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11LLL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨1809412879832576,[9, 2, 10, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21775938646927360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨42901702718958592,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5570539792209408,[4, 0, 9, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR11LLR : native3View.lookup (321,248,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,248,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11LRL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨1809412879832576,[9, 2, 10, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21775938646927360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨42901702718958592,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5570539792209408,[4, 0, 9, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR11LRR : native3View.lookup (321,248,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,248,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (321,248,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,14148475504056880),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12L : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12LL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12LLL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨1809412879832576,[9, 2, 10, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21775938646927360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨42901702718958592,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5570539792209408,[4, 0, 9, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR12LLR : native3View.lookup (321,248,2,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,248,2,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12LRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨1809412879832576,[9, 2, 10, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21775938646927360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨42901702718958592,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5570539792209408,[4, 0, 9, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR12LRR : native3View.lookup (321,248,3,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,248,3,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12RL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12RRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨1809412879832576,[9, 2, 10, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21775938646927360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨42901702718958592,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5570539792209408,[4, 0, 9, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR12RRR : native3View.lookup (321,248,4,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,248,4,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (321,248,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,14148475504056880),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13L : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13LL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13LLL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨1809412879832576,[9, 2, 10, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21775938646927360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨42901702718958592,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5570539792209408,[4, 0, 9, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR13LLR : native3View.lookup (321,248,5,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,248,5,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13LRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨1809412879832576,[9, 2, 10, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21775938646927360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨42901702718958592,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5570539792209408,[4, 0, 9, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR13LRR : native3View.lookup (321,248,6,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,248,6,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13RL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,0) .done (.branch (2,3) .done .done))) .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (321,248,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,14148475504056880),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14LL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14LLL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨42021532823045120,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30036061214882816,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR14LLR : native3View.lookup (321,249,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,249,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14LRL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨42021532823045120,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30036061214882816,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR14LRR : native3View.lookup (321,249,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,249,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨42021532823045120,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30036061214882816,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (321,249,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,14148475504056880),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15L : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15LL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15LLL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨42021532823045120,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30036061214882816,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR15LLR : native3View.lookup (321,249,2,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,249,2,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15LRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨42021532823045120,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30036061214882816,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR15LRR : native3View.lookup (321,249,3,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(321,249,3,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨42021532823045120,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30036061214882816,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (321,249,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0321B004
