import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨30110130954546432,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1851197650018560,[7, 0, 8, 2, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14233467244348672,[1, 4, 7, 0, 8, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5994933759241472,[7, 0, 9, 2, 5, 3, 1, 11, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨915747176163072,[3, 1, 11, 6, 4, 7, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨10343149768553472,[12, 0, 9, 2, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8608967485056256,[9, 2, 10, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LRL : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨30110130954546432,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1851197650018560,[7, 0, 8, 2, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14233467244348672,[1, 4, 7, 0, 8, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5994933759241472,[7, 0, 9, 2, 5, 3, 1, 11, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨915747176163072,[3, 1, 11, 6, 4, 7, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨10343149768553472,[12, 0, 9, 2, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8608967485056256,[9, 2, 10, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,355,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LL : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(0,3537118876014220),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨10212316051001344,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18909078074083328,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨14475540755071744,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨28460659157771520,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (334,356,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨10212316051001344,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18909078074083328,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨14475540755071744,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨28460659157771520,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 4, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,356,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR03LL : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR03LRL : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨10212316051001344,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18909078074083328,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨14475540755071744,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨28460659157771520,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,356,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,356,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR05L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨10212316051001344,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18909078074083328,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨14475540755071744,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨28460659157771520,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,356,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LLL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨10212316051001344,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18909078074083328,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨14475540755071744,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨28460659157771520,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (334,356,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,356,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LRL : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨10212316051001344,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18909078074083328,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨14475540755071744,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨28460659157771520,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LRR : native3View.lookup (334,356,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,356,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,356,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR07LL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR07LLL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨10212316051001344,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18909078074083328,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨14475540755071744,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨28460659157771520,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR07LRL : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨10212316051001344,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18909078074083328,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨14475540755071744,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨28460659157771520,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,356,6,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,357,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR09LL : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR09LRL : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (334,357,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,357,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,357,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10L : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,357,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11L : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,357,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR12LL : Box := [(16506554754733027,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR12LLL : Box := [(16506554754733027,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (334,357,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,357,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(16506554754733027,18864634005409174),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(16506554754733027,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR12LRL : Box := [(16506554754733027,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (334,357,2,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,357,2,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(16506554754733027,18864634005409174),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,357,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨48910811567875328,[0, 8, 2, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3509275535619584,[4, 0, 8, 2, 3, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2811839413200896,[2, 3, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3766218031475456,[4, 0, 8, 2, 5, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13059449489756672,[0, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 0 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (334,359,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨48910811567875328,[0, 8, 2, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3509275535619584,[4, 0, 8, 2, 3, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2811839413200896,[2, 3, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3766218031475456,[4, 0, 8, 2, 5, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13059449489756672,[0, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14RLR : native3View.lookup (334,359,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,359,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 0 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,359,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LL : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LLL : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (334,362,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,362,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LRL : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15LRR : native3View.lookup (334,362,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,362,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,362,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B007
