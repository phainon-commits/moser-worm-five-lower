import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B066
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR00LL : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR00LRL : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

theorem exactR00LRL : native3View.lookup (369,2785,10,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2785,10,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

theorem exactR00LRR : native3View.lookup (369,2785,11,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2785,11,0),boxR00LRR,exactR00LRR,hit⟩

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

def boxR00R : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]

def boxR00RL : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]

def boxR00RRL : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]

theorem exactR00RRL : native3View.lookup (369,2785,12,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2785,12,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]

theorem exactR00RRR : native3View.lookup (369,2785,13,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2785,13,0),boxR00RRR,exactR00RRR,hit⟩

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

theorem source_R00 : hybridView.lookup (369,2785,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨4632937417039872,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8197679928942336,[1, 6, 12, 0, 7, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35551509369193216,[12, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23675467322752512,[0, 8, 1, 6, 12]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01RRL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR01RRL : native3View.lookup (369,2792,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2792,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR01RRR : native3View.lookup (369,2792,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2792,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,2792,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨4632937417039872,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8197679928942336,[1, 6, 12, 0, 7, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35551509369193216,[12, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23675467322752512,[0, 8, 1, 6, 12]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR02RLR : native3View.lookup (369,2792,2,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2792,2,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (2,1) (.branch (0,3) .done (.branch (2,0) .done .done)) .done)) .done)))

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,2792,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨4632937417039872,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8197679928942336,[1, 6, 12, 0, 7, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35551509369193216,[12, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23675467322752512,[0, 8, 1, 6, 12]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR03LRL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR03LRL : native3View.lookup (369,2792,4,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2792,4,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR03LRR : native3View.lookup (369,2792,5,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2792,5,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,2792,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨4632937417039872,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8197679928942336,[1, 6, 12, 0, 7, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35551509369193216,[12, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23675467322752512,[0, 8, 1, 6, 12]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR04LLR : native3View.lookup (369,2792,6,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2792,6,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04LRL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨4632937417039872,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8197679928942336,[1, 6, 12, 0, 7, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35551509369193216,[12, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23675467322752512,[0, 8, 1, 6, 12]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR04LRR : native3View.lookup (369,2792,7,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2792,7,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,2792,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(66026219018932111,70742377520284405),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR05LLL : native3View.lookup (369,2796,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2796,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(70742377520284405,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR05LLR : native3View.lookup (369,2796,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2796,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR05LRL : Box := [(66026219018932111,70742377520284405),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR05LRL : native3View.lookup (369,2796,2,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2796,2,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(70742377520284405,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 0 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR05RL : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR05RLL : Box := [(66026219018932111,70742377520284405),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (369,2796,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2796,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(70742377520284405,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR05RLR : native3View.lookup (369,2796,4,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2796,4,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 0 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,2796,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR06LLL : Box := [(66026219018932111,70742377520284405),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR06LLL : native3View.lookup (369,2796,5,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2796,5,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(70742377520284405,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR06LLR : native3View.lookup (369,2796,6,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2796,6,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 0 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR06LRL : Box := [(66026219018932111,70742377520284405),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(70742377520284405,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 0 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR06RLL : Box := [(66026219018932111,70742377520284405),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR06RLL : native3View.lookup (369,2796,7,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2796,7,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(70742377520284405,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR06RLR : native3View.lookup (369,2796,8,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2796,8,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 0 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,2796,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(66026219018932111,70742377520284405),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR07LLL : native3View.lookup (369,2796,9,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2796,9,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(70742377520284405,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 0 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR07LRL : Box := [(66026219018932111,70742377520284405),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR07LRL : native3View.lookup (369,2796,10,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2796,10,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(70742377520284405,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 0 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(66026219018932111,70742377520284405),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR07RLL : native3View.lookup (369,2796,11,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2796,11,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(70742377520284405,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR07RLR : native3View.lookup (369,2796,12,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2796,12,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 0 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,2796,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR08LLL : native3View.lookup (369,2797,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR08LLR : native3View.lookup (369,2797,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 0 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08LRL : Box := [(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR08LRL : native3View.lookup (369,2797,2,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,2,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR08LRR : native3View.lookup (369,2797,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,3,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 0 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08RL : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08RLL : Box := [(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR08RLL : native3View.lookup (369,2797,4,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,4,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR08RLR : native3View.lookup (369,2797,5,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,5,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 0 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08RRL : Box := [(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR08RRL : native3View.lookup (369,2797,6,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,6,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR08RRR : native3View.lookup (369,2797,7,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,7,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 0 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,2797,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09LL : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR09LLL : native3View.lookup (369,2797,8,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,8,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR09LLR : native3View.lookup (369,2797,9,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,9,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 0 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09LRL : Box := [(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR09LRL : native3View.lookup (369,2797,10,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,10,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 0 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09RL : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09RLL : Box := [(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (369,2797,11,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,11,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR09RLR : native3View.lookup (369,2797,12,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,12,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 0 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09RRL : Box := [(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR09RRL : native3View.lookup (369,2797,13,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,13,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR09RRR : native3View.lookup (369,2797,14,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,14,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 0 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,2797,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (369,2797,15,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,15,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 0 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10RL : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR10RLL : native3View.lookup (369,2797,16,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,16,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR10RLR : native3View.lookup (369,2797,17,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,17,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 0 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10RRL : Box := [(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR10RRR : native3View.lookup (369,2797,18,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2797,18,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 0 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,2797,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR11L : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR11RL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR11RLL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

theorem exactR11RLL : native3View.lookup (369,2801,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2801,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

theorem exactR11RLR : native3View.lookup (369,2801,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2801,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,2801,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR12L : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR12RL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR12RLL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

theorem exactR12RLR : native3View.lookup (369,2801,2,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2801,2,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,2801,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR13L : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR13LL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR13LLL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

theorem exactR13LLL : native3View.lookup (369,2801,3,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2801,3,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

theorem exactR13LLR : native3View.lookup (369,2801,4,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2801,4,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR13LRL : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

theorem exactR13LRL : native3View.lookup (369,2801,5,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2801,5,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

theorem exactR13LRR : native3View.lookup (369,2801,6,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2801,6,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,2801,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR14L : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-4305441243766195,0),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,2801,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR15RLL : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR15RLL : native3View.lookup (369,2837,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2837,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 4 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR15RRL : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR15RRL : native3View.lookup (369,2837,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2837,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 4 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,2837,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B066
