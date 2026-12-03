import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B149
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (113,5477,9,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5477,9,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨22403994022998272,[3, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17584446925199104,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨898354135642880,[7, 0, 9, 8, 5, 10, 3]⟩,.terminal⟩,⟨⟨15294124385140992,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨827913674351872,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨3297615952585472,[7, 0, 8, 2, 10, 3]⟩,.terminal⟩,⟨⟨10955633712826112,[7, 0, 8, 5, 10, 3]⟩,.terminal⟩,⟨⟨795511229183232,[11, 7, 12, 0, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00LRL : Box := [(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨22403994022998272,[3, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17584446925199104,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨898354135642880,[7, 0, 9, 8, 5, 10, 3]⟩,.terminal⟩,⟨⟨15294124385140992,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨827913674351872,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨3297615952585472,[7, 0, 8, 2, 10, 3]⟩,.terminal⟩,⟨⟨10955633712826112,[7, 0, 8, 5, 10, 3]⟩,.terminal⟩,⟨⟨795511229183232,[11, 7, 12, 0, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR00RLL : native3View.lookup (113,5477,10,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5477,10,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨22403994022998272,[3, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17584446925199104,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨898354135642880,[7, 0, 9, 8, 5, 10, 3]⟩,.terminal⟩,⟨⟨15294124385140992,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨827913674351872,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨3297615952585472,[7, 0, 8, 2, 10, 3]⟩,.terminal⟩,⟨⟨10955633712826112,[7, 0, 8, 5, 10, 3]⟩,.terminal⟩,⟨⟨795511229183232,[11, 7, 12, 0, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR00RRL : Box := [(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨22403994022998272,[3, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17584446925199104,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨898354135642880,[7, 0, 9, 8, 5, 10, 3]⟩,.terminal⟩,⟨⟨15294124385140992,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨827913674351872,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨3297615952585472,[7, 0, 8, 2, 10, 3]⟩,.terminal⟩,⟨⟨10955633712826112,[7, 0, 8, 5, 10, 3]⟩,.terminal⟩,⟨⟨795511229183232,[11, 7, 12, 0, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,5477,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR01LLR : native3View.lookup (113,5479,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5479,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01LRL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 3, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR01LRR : native3View.lookup (113,5479,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5479,1,0),boxR01LRR,exactR01LRR,hit⟩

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

def boxR01R : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR01RLL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR01RLR : native3View.lookup (113,5479,2,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5479,2,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01RRL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR01RRR : native3View.lookup (113,5479,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5479,3,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (113,5479,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,1) (.branch (1,3) (.branch (0,0) .done .done) .done) .done))) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,5493,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-1076360310941549,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-1076360310941549,0)]

def boxR03LL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-1076360310941549,0)]

def boxR03LLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-1076360310941549,0)]

theorem exactR03LLL : native3View.lookup (113,5493,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5493,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-1076360310941549,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-1076360310941549,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨24636390862203136,[1, 11, 7, 12, 0, 8, 2, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8946613260970240,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨1018173576229632,[3, 4, 0, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2099921987808512,[1, 11, 7, 12, 0, 9, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24663240122964736,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨5895213965798400,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4798040261953280,[11, 7, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-1076360310941549,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,5493,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-1076360310941549,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def boxR04RL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def boxR04RLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR04RLR : native3View.lookup (113,5494,0,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5494,0,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def boxR04RRL : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR04RRR : native3View.lookup (113,5494,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5494,1,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,5494,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def boxR05RLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR05RLL : native3View.lookup (113,5494,2,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5494,2,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 3, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,5494,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(0,2719696793371278),(-1076360310941549,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def boxR06LL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def boxR06LLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR06LLL : native3View.lookup (113,5494,3,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5494,3,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR06LLR : native3View.lookup (113,5494,4,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5494,4,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def boxR06LRL : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR06LRL : native3View.lookup (113,5494,5,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5494,5,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR06LRR : native3View.lookup (113,5494,6,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5494,6,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(0,2719696793371278),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,5494,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(-1076360310941549,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def boxR07LL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done) .done)

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def boxR07LRL : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR07LRL : native3View.lookup (113,5494,7,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5494,7,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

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

def boxR07R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,2719696793371278),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,5494,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(0,2719696793371278),(-1076360310941549,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def boxR08LLL : Box := [(61310060517579817,66026219018932111),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 3, 11, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(61310060517579817,66026219018932111),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR08LLR : native3View.lookup (113,5494,8,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5494,8,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,66026219018932111),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 3, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(0,2719696793371278),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,5494,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(-1076360310941549,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,0) .done .done) .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,2719696793371278),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 6, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,5494,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR10L : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR10LL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR10LRL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR10LRR : native3View.lookup (113,5498,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5498,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR10RL : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR10RRL : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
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

theorem source_R10 : hybridView.lookup (113,5498,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR11L : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR11LL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR11LLL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR11LLR : native3View.lookup (113,5498,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5498,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,5498,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR12LL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR12LRL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR12LRR : native3View.lookup (113,5501,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5501,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,5501,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR13L : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR13LL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR13LLL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR13LLR : native3View.lookup (113,5501,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5501,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR13LRL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,5501,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-1076360310941549,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def boxR14RLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR14RLR : native3View.lookup (113,5505,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5505,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def boxR14RRL : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR14RRR : native3View.lookup (113,5505,1,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5505,1,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,5505,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-1076360310941549,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def boxR15RLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR15RLL : native3View.lookup (113,5505,2,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5505,2,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR15RLR : native3View.lookup (113,5505,3,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5505,3,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 3, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,5505,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B149
