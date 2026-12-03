import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B068
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨20265881180214784,[9, 6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22916616882009344,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12220135458360832,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12821458231150080,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2345830481648640,[6, 2, 7, 10, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1487671804544256,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) .done .done)))))

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (2,0) (.branch (2,1) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (784,10861,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (784,10861,5,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10861,5,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨20265881180214784,[9, 6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22916616882009344,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12220135458360832,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12821458231150080,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2345830481648640,[6, 2, 7, 10, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1487671804544256,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (1,1) .done .done))))

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LRL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨20265881180214784,[9, 6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22916616882009344,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12220135458360832,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12821458231150080,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2345830481648640,[6, 2, 7, 10, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1487671804544256,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (2,1) .done .done))))

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR01RLL : native3View.lookup (784,10861,6,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10861,6,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (784,10861,7,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10861,7,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR01RRL : native3View.lookup (784,10861,8,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10861,8,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (784,10861,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR02LLL : native3View.lookup (784,10865,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10865,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR02LLR : native3View.lookup (784,10865,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10865,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR02LRL : native3View.lookup (784,10865,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10865,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨7218034480742144,[2, 7, 10, 1, 11, 8, 5, 4, 12, 0, 9, 6]⟩,(.cut 5 11 true (.side 5 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9430821149475584,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25421765520562688,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨11344498897841920,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨13933156815751680,[6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1115044441649152,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3594272731904768,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) .done (.branch (1,3) .done .done))))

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
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨7218034480742144,[2, 7, 10, 1, 11, 8, 5, 4, 12, 0, 9, 6]⟩,(.cut 5 11 true (.side 5 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9430821149475584,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25421765520562688,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨11344498897841920,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨13933156815751680,[6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1115044441649152,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3594272731904768,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (1,0) (.branch (2,1) .done (.branch (1,3) .done .done)) .done) .done)) .done)))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (784,10865,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨7218034480742144,[2, 7, 10, 1, 11, 8, 5, 4, 12, 0, 9, 6]⟩,(.cut 5 11 true (.side 5 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9430821149475584,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25421765520562688,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨11344498897841920,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨13933156815751680,[6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1115044441649152,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3594272731904768,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) .done .done)))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (784,10865,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨7218034480742144,[2, 7, 10, 1, 11, 8, 5, 4, 12, 0, 9, 6]⟩,(.cut 5 11 true (.side 5 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9430821149475584,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25421765520562688,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨11344498897841920,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨13933156815751680,[6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1115044441649152,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3594272731904768,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (2,3) (.branch (0,1) .done (.branch (2,0) .done .done)) .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (784,10865,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (784,10870,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LLR : native3View.lookup (784,10870,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨46313465722274048,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11056736962412032,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828795379632896,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4063045376614400,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3795550596994560,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨46313465722274048,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11056736962412032,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828795379632896,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4063045376614400,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3795550596994560,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (784,10870,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (784,10870,2,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,2,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LLR : native3View.lookup (784,10870,3,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,3,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨46313465722274048,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11056736962412032,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828795379632896,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4063045376614400,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3795550596994560,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (1,3) .done .done))

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (784,10870,4,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,4,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨46313465722274048,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11056736962412032,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828795379632896,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4063045376614400,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3795550596994560,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (784,10870,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (784,10870,5,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,5,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (784,10870,6,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,6,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨46313465722274048,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11056736962412032,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828795379632896,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4063045376614400,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3795550596994560,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (1,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done))

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (784,10870,7,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,7,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨46313465722274048,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11056736962412032,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828795379632896,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4063045376614400,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3795550596994560,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (784,10870,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (784,10870,8,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,8,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (784,10870,9,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,9,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 3 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (784,10870,10,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,10,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (784,10870,11,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,11,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨46313465722274048,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11056736962412032,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828795379632896,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4063045376614400,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3795550596994560,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (784,10870,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨46313465722274048,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11056736962412032,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828795379632896,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4063045376614400,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3795550596994560,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LRL : native3View.lookup (784,10870,12,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,12,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (784,10870,13,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,13,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨46313465722274048,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11056736962412032,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828795379632896,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4063045376614400,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3795550596994560,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (784,10870,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨46313465722274048,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11056736962412032,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828795379632896,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4063045376614400,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3795550596994560,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (1,3) (.branch (2,0) (.branch (0,0) .done .done) .done) .done))

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (784,10870,14,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,14,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (784,10870,15,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,15,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) (.branch (0,3) .done .done) .done)

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨46313465722274048,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11056736962412032,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828795379632896,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4063045376614400,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3795550596994560,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,10870,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (784,10870,16,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,16,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (784,10870,17,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,17,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (784,10870,18,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,18,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LRR : native3View.lookup (784,10870,19,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,19,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨46313465722274048,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11056736962412032,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828795379632896,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4063045376614400,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3795550596994560,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (784,10870,6,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (784,10870,20,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,20,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LLR : native3View.lookup (784,10870,21,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,21,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (784,10870,22,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,22,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (784,10870,23,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10870,23,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨46313465722274048,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11056736962412032,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828795379632896,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4063045376614400,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3795550596994560,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (784,10870,7,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13LLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨34060360449152768,[12, 0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16201516672704256,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15886279713199104,[7, 1, 11, 3, 4, 12, 0, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3719197631415808,[7, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2190239571456000,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨34060360449152768,[12, 0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16201516672704256,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15886279713199104,[7, 1, 11, 3, 4, 12, 0, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3719197631415808,[7, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2190239571456000,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13RLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR13RLL : native3View.lookup (784,10880,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10880,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (784,10880,1,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10880,1,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨34060360449152768,[12, 0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16201516672704256,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15886279713199104,[7, 1, 11, 3, 4, 12, 0, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3719197631415808,[7, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2190239571456000,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (784,10880,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨15020748366102784,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12355830228755456,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨44181189246867200,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨499826196202496,[0, 6, 2, 1, 5]⟩,.terminal⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done .done)) .done) .done)))

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨15020748366102784,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12355830228755456,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨44181189246867200,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨499826196202496,[0, 6, 2, 1, 5]⟩,.terminal⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (2,1) .done .done) .done) .done)))

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (784,10883,0,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10883,0,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨15020748366102784,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12355830228755456,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨44181189246867200,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨499826196202496,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (784,10883,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (784,10883,1,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10883,1,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨15020748366102784,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12355830228755456,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨44181189246867200,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨499826196202496,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (784,10883,2,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10883,2,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨15020748366102784,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12355830228755456,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨44181189246867200,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨499826196202496,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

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

def boxR15R : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (784,10883,3,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10883,3,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨15020748366102784,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12355830228755456,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨44181189246867200,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨499826196202496,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (784,10883,4,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10883,4,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨15020748366102784,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12355830228755456,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨44181189246867200,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨499826196202496,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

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

theorem source_R15 : hybridView.lookup (784,10883,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B068
